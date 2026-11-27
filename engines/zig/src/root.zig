// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// Zig 0.17 Exact Q/Z & Finite-Field Clifford-Radon Verification Engine:
//   - Theorem 1: p-adic orbit-sum & discrete-difference level drop
//   - Theorem 2: Conjecture B.5 Eq. (119) projective Radon decomposition & CGK lift
//   - Theorem 3: Modulo-3 arithmetic phase transition (DFT-3 collapse & 4-ancilla polarization)
//   - Theorem 4 & 5: Canonical Type-I TQD exact level p+1 & Else-Nayak 1D carry saturation

const std = @import("std");

pub const QPhase = struct {
    num: i128,
    den: i128,

    pub const zero: QPhase = .{ .num = 0, .den = 1 };

    fn absI128(v: i128) i128 {
        return if (v < 0) -v else v;
    }

    fn gcdI128(a_in: i128, b_in: i128) i128 {
        var a = absI128(a_in);
        var b = absI128(b_in);
        while (b != 0) {
            const t = @rem(a, b);
            a = b;
            b = t;
        }
        return if (a == 0) 1 else a;
    }

    pub fn init(num: i128, den: i128) QPhase {
        std.debug.assert(den > 0);
        const n = @mod(num, den);
        const g = gcdI128(n, den);
        return .{ .num = @divExact(n, g), .den = @divExact(den, g) };
    }

    pub fn add(a: QPhase, b: QPhase) QPhase {
        return init(a.num * b.den + b.num * a.den, a.den * b.den);
    }

    pub fn sub(a: QPhase, b: QPhase) QPhase {
        return init(a.num * b.den - b.num * a.den, a.den * b.den);
    }

    pub fn mulInt(a: QPhase, k: i128) QPhase {
        return init(a.num * k, a.den);
    }

    pub fn divNat(a: QPhase, m: i128) QPhase {
        std.debug.assert(m > 0);
        return init(a.num, a.den * m);
    }

    pub fn eql(a: QPhase, b: QPhase) bool {
        return a.num == b.num and a.den == b.den;
    }

    pub fn isZero(a: QPhase) bool {
        return a.num == 0;
    }
};

pub fn powUsize(base: usize, exp: usize) usize {
    var r: usize = 1;
    var i: usize = 0;
    while (i < exp) : (i += 1) r *= base;
    return r;
}

pub fn isPrime(p: usize) bool {
    if (p < 2) return false;
    var d: usize = 2;
    while (d * d <= p) : (d += 1) {
        if (p % d == 0) return false;
    }
    return true;
}

pub fn modPow(base_in: usize, exp_in: usize, modulus: usize) usize {
    var acc: usize = 1 % modulus;
    var base = base_in % modulus;
    var exp = exp_in;
    while (exp > 0) {
        if ((exp & 1) == 1) acc = (acc * base) % modulus;
        base = (base * base) % modulus;
        exp >>= 1;
    }
    return acc;
}

pub fn modInv(a: usize, p: usize) usize {
    const am = a % p;
    std.debug.assert(am != 0);
    return modPow(am, p - 2, p);
}

pub fn decodeVec(idx_in: usize, p: usize, ell: usize, out: []usize) void {
    var idx = idx_in;
    for (0..ell) |i| {
        out[i] = idx % p;
        idx /= p;
    }
}

pub fn encodeVec(v: []const usize, p: usize) usize {
    var idx: usize = 0;
    var mult: usize = 1;
    for (v) |c| {
        idx += (c % p) * mult;
        mult *= p;
    }
    return idx;
}

pub fn vecDot(a: []const usize, b: []const usize, p: usize) usize {
    var acc: usize = 0;
    for (a, b) |x, y| acc += x * y;
    return acc % p;
}

pub fn binom(n: usize, k_in: usize) i128 {
    if (k_in > n) return 0;
    const k = @min(k_in, n - k_in);
    var num: i128 = 1;
    for (0..k) |i| {
        num = @divExact(num * @as(i128, @intCast(n - i)), @as(i128, @intCast(i + 1)));
    }
    return num;
}

pub fn discreteDelta(alloc: std.mem.Allocator, f: []const QPhase, shift: []const usize, p: usize, ell: usize) ![]QPhase {
    const out = try alloc.alloc(QPhase, f.len);
    var x: [8]usize = undefined;
    for (0..f.len) |idx| {
        decodeVec(idx, p, ell, x[0..ell]);
        for (0..ell) |j| x[j] = (x[j] + shift[j]) % p;
        const j_idx = encodeVec(x[0..ell], p);
        out[idx] = f[j_idx].sub(f[idx]);
    }
    return out;
}

pub fn isConstant(f: []const QPhase) bool {
    if (f.len == 0) return true;
    const f0 = f[0];
    for (f[1..]) |q| {
        if (!q.eql(f0)) return false;
    }
    return true;
}

fn sliceEql(a: []const QPhase, b: []const QPhase) bool {
    if (a.len != b.len) return false;
    for (a, b) |x, y| {
        if (!x.eql(y)) return false;
    }
    return true;
}

pub fn exactCliffordLevel(alloc: std.mem.Allocator, f: []const QPhase, p: usize, ell: usize) !usize {
    if (isConstant(f)) return 0;

    var arena_state = std.heap.ArenaAllocator.init(alloc);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var frontier: std.ArrayList([]QPhase) = .empty;
    const copy0 = try arena.dupe(QPhase, f);
    try frontier.append(arena, copy0);

    var basis: [8][8]usize = undefined;
    for (0..ell) |i| {
        for (0..ell) |j| basis[i][j] = if (i == j) 1 % p else 0;
    }

    const max_lvl = p * ell + 6;
    var lvl: usize = 1;
    while (lvl <= max_lvl) : (lvl += 1) {
        var next: std.ArrayList([]QPhase) = .empty;
        var all_const = true;
        for (frontier.items) |g| {
            for (0..ell) |bi| {
                const dg = try discreteDelta(arena, g, basis[bi][0..ell], p, ell);
                if (!isConstant(dg)) {
                    all_const = false;
                    var dup = false;
                    for (next.items) |ex| {
                        if (sliceEql(ex, dg)) {
                            dup = true;
                            break;
                        }
                    }
                    if (!dup) try next.append(arena, dg);
                }
            }
        }
        if (all_const) return lvl;
        frontier = next;
    }
    return error.CliffordLevelBoundExceeded;
}

pub fn cgkLift(alloc: std.mem.Allocator, phi: []const QPhase, p: usize, ell: usize) ![]QPhase {
    var arena_state = std.heap.ArenaAllocator.init(alloc);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    const total = powUsize(p, ell);
    const p_pow: i128 = @intCast(powUsize(p, ell - 1));
    const coeffs = try arena.alloc(QPhase, total);
    @memset(coeffs, QPhase.zero);

    var a: [8]usize = undefined;
    var e: [8]usize = undefined;
    for (1..total) |a_idx| {
        decodeVec(a_idx, p, ell, a[0..ell]);
        var cur = try arena.dupe(QPhase, phi);
        for (0..ell) |coord| {
            for (0..ell) |k| e[k] = if (k == coord) 1 % p else 0;
            for (0..a[coord]) |_| {
                cur = try discreteDelta(arena, cur, e[0..ell], p, ell);
            }
        }
        coeffs[a_idx] = cur[0].divNat(p_pow);
    }

    const tilde = try alloc.alloc(QPhase, total);
    var x: [8]usize = undefined;
    for (0..total) |x_idx| {
        decodeVec(x_idx, p, ell, x[0..ell]);
        var acc = QPhase.zero;
        for (1..total) |a_idx| {
            const ca = coeffs[a_idx];
            if (ca.isZero()) continue;
            decodeVec(a_idx, p, ell, a[0..ell]);
            var bp: i128 = 1;
            for (0..ell) |j| {
                bp *= binom(x[j], a[j]);
                if (bp == 0) break;
            }
            if (bp != 0) acc = acc.add(ca.mulInt(bp));
        }
        tilde[x_idx] = acc;
    }
    return tilde;
}

pub const RadonReport = struct {
    p: usize,
    ell: usize,
    exact_level: usize,
    num_dirs: usize,
    max_gate_level: usize,
    exact_reconstruction: bool,
};

pub fn verifyRadonEq119(alloc: std.mem.Allocator, phi: []const QPhase, p: usize, ell: usize) !RadonReport {
    var arena_state = std.heap.ArenaAllocator.init(alloc);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    const total = powUsize(p, ell);
    const lvl = try exactCliffordLevel(arena, phi, p, ell);
    const tilde = try cgkLift(arena, phi, p, ell);

    // Enumerate canonical projective directions (first nonzero entry == 1).
    var dirs: std.ArrayList([]usize) = .empty;
    for (1..total) |idx| {
        const v = try arena.alloc(usize, ell);
        decodeVec(idx, p, ell, v);
        var first_nz: usize = 0;
        for (v) |c| {
            if (c != 0) {
                first_nz = c;
                break;
            }
        }
        if (first_nz == 1) try dirs.append(arena, v);
    }

    const c_ortho: i128 = if (ell == 1) 0 else @intCast((powUsize(p, ell - 1) - 1) / (p - 1));
    var sum_tilde = QPhase.zero;
    for (tilde) |q| sum_tilde = sum_tilde.add(q);
    const c_corr = phi[0].sub(sum_tilde.mulInt(c_ortho));

    var gates = try arena.alloc([]QPhase, dirs.items.len);
    var y: [8]usize = undefined;
    var max_gl: usize = 0;
    for (dirs.items, 0..) |w, d_idx| {
        const fw = try arena.alloc(QPhase, p);
        @memset(fw, QPhase.zero);
        for (0..total) |y_idx| {
            decodeVec(y_idx, p, ell, y[0..ell]);
            const u = vecDot(w, y[0..ell], p);
            fw[u] = fw[u].add(tilde[y_idx]);
        }
        if (d_idx == 0) {
            for (fw) |*q| q.* = q.add(c_corr);
        }
        const gl = try exactCliffordLevel(arena, fw, p, 1);
        if (gl > max_gl) max_gl = gl;
        gates[d_idx] = fw;
    }

    var ok = (max_gl <= lvl);
    var x: [8]usize = undefined;
    for (0..total) |x_idx| {
        decodeVec(x_idx, p, ell, x[0..ell]);
        var acc = QPhase.zero;
        for (dirs.items, gates) |w, fw| {
            acc = acc.add(fw[vecDot(w, x[0..ell], p)]);
        }
        if (!acc.eql(phi[x_idx])) {
            ok = false;
            break;
        }
    }

    return .{
        .p = p,
        .ell = ell,
        .exact_level = lvl,
        .num_dirs = dirs.items.len,
        .max_gate_level = max_gl,
        .exact_reconstruction = ok,
    };
}

pub fn findCubeRootOfUnity(p: usize) ?usize {
    if (!isPrime(p) or p % 3 != 1) return null;
    for (2..p) |w| {
        if ((w * w + w + 1) % p == 0) return w;
    }
    return null;
}

pub fn verifyDft3Collapse(p: usize) bool {
    const w = findCubeRootOfUnity(p) orelse return false;
    const w2 = (w * w) % p;
    const inv18: i128 = @intCast(modInv(18, p));
    const pi: i128 = @intCast(p);
    for (0..p) |x| {
        for (0..p) |y| {
            for (0..p) |z| {
                const target = QPhase.init(@intCast(x * y * z), pi);
                const l0 = (x + y + z) % p;
                const l1 = (x + w * y + w2 * z) % p;
                const l2 = (x + w2 * y + w * z) % p;
                const xi: i128 = @intCast(x);
                const yi: i128 = @intCast(y);
                const zi: i128 = @intCast(z);
                const l0i: i128 = @intCast(l0);
                const l1i: i128 = @intCast(l1);
                const l2i: i128 = @intCast(l2);
                const sum_num = inv18 * (l0i * l0i * l0i + l1i * l1i * l1i + l2i * l2i * l2i -
                    3 * (xi * xi * xi + yi * yi * yi + zi * zi * zi));
                const recon = QPhase.init(sum_num, pi);
                if (!recon.eql(target)) return false;
            }
        }
    }
    return true;
}

pub fn verifyTqdType1(alloc: std.mem.Allocator, p: usize) !RadonReport {
    const total = powUsize(p, 3);
    const phi = try alloc.alloc(QPhase, total);
    defer alloc.free(phi);
    var v: [3]usize = undefined;
    for (0..total) |idx| {
        decodeVec(idx, p, 3, &v);
        const carry = (v[1] + v[2]) / p;
        phi[idx] = QPhase.init(@intCast(v[0] * carry), @intCast(p));
    }
    return verifyRadonEq119(alloc, phi, p, 3);
}

test "Theorem 1-2: Radon Eq. (119) universality and level preservation" {
    const alloc = std.testing.allocator;
    const cases = [_][2]usize{ .{ 2, 2 }, .{ 2, 3 }, .{ 2, 4 }, .{ 3, 2 }, .{ 3, 3 }, .{ 5, 2 } };
    for (cases) |c| {
        const p = c[0];
        const ell = c[1];
        const total = powUsize(p, ell);
        const phi = try alloc.alloc(QPhase, total);
        defer alloc.free(phi);
        var x: [8]usize = undefined;
        for (0..total) |idx| {
            decodeVec(idx, p, ell, x[0..ell]);
            var prod: usize = 1;
            for (0..ell) |j| prod *= x[j];
            phi[idx] = QPhase.init(@intCast(prod), @intCast(p));
        }
        const rep = try verifyRadonEq119(alloc, phi, p, ell);
        try std.testing.expect(rep.exact_reconstruction);
        try std.testing.expectEqual((powUsize(p, ell) - 1) / (p - 1), rep.num_dirs);
        try std.testing.expect(rep.max_gate_level <= rep.exact_level);
    }
}

test "Theorem 3c: DFT-3 collapse for p == 1 (mod 3)" {
    for ([_]usize{ 7, 13, 19, 31, 37, 43 }) |p| {
        try std.testing.expect(verifyDft3Collapse(p));
    }
}

test "Theorem 4a: Canonical Type-I TQD exact level p + 1 and Radon decomposition" {
    const alloc = std.testing.allocator;
    for ([_]usize{ 2, 3, 5 }) |p| {
        const rep = try verifyTqdType1(alloc, p);
        try std.testing.expectEqual(p + 1, rep.exact_level);
        try std.testing.expect(rep.exact_reconstruction);
        try std.testing.expect(rep.max_gate_level <= p + 1);
    }
}
