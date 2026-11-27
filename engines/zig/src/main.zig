// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

const std = @import("std");
const Io = std.Io;
const eng = @import("radon_engine");

pub fn main(init: std.process.Init) !void {
    const arena = init.arena.allocator();
    const args = try init.minimal.args.toSlice(arena);
    var json_mode = false;
    for (args) |arg| {
        if (std.mem.eql(u8, arg, "--json")) json_mode = true;
    }

    var stdout_buf: [4096]u8 = undefined;
    var stdout_writer_state: Io.File.Writer = .init(.stdout(), init.io, &stdout_buf);
    const out = &stdout_writer_state.interface;

    const radon_cases = [_][2]usize{ .{ 2, 2 }, .{ 2, 3 }, .{ 2, 4 }, .{ 3, 2 }, .{ 3, 3 }, .{ 5, 2 } };
    var all_pass = true;
    var radon_reports: [radon_cases.len]eng.RadonReport = undefined;
    for (radon_cases, 0..) |c, i| {
        const p = c[0];
        const ell = c[1];
        const total = eng.powUsize(p, ell);
        const phi = try arena.alloc(eng.QPhase, total);
        var x: [8]usize = undefined;
        for (0..total) |idx| {
            eng.decodeVec(idx, p, ell, x[0..ell]);
            var prod: usize = 1;
            for (0..ell) |j| prod *= x[j];
            phi[idx] = eng.QPhase.init(@intCast(prod), @intCast(p));
        }
        const rep = try eng.verifyRadonEq119(arena, phi, p, ell);
        radon_reports[i] = rep;
        if (!rep.exact_reconstruction) all_pass = false;
    }

    const dft_primes = [_]usize{ 7, 13, 19, 31, 37, 43 };
    var dft_ok: [dft_primes.len]bool = undefined;
    for (dft_primes, 0..) |p, i| {
        dft_ok[i] = eng.verifyDft3Collapse(p);
        if (!dft_ok[i]) all_pass = false;
    }

    const tqd_primes = [_]usize{ 2, 3, 5 };
    var tqd_reports: [tqd_primes.len]eng.RadonReport = undefined;
    for (tqd_primes, 0..) |p, i| {
        tqd_reports[i] = try eng.verifyTqdType1(arena, p);
        if (tqd_reports[i].exact_level != p + 1 or !tqd_reports[i].exact_reconstruction) all_pass = false;
    }

    if (json_mode) {
        try out.print("{{\n  \"engine\": \"zig-0.17-exact-radon\",\n  \"radon_eq119\": [\n", .{});
        for (radon_reports, 0..) |r, i| {
            const comma: []const u8 = if (i + 1 < radon_reports.len) "," else "";
            try out.print(
                "    {{\"p\": {d}, \"ell\": {d}, \"exact_level\": {d}, \"num_dirs\": {d}, \"max_gate_level\": {d}, \"pass\": {}}}{s}\n",
                .{ r.p, r.ell, r.exact_level, r.num_dirs, r.max_gate_level, r.exact_reconstruction, comma },
            );
        }
        try out.print("  ],\n  \"dft3_collapse\": [\n", .{});
        for (dft_primes, 0..) |p, i| {
            const comma: []const u8 = if (i + 1 < dft_primes.len) "," else "";
            const w = eng.findCubeRootOfUnity(p) orelse 0;
            try out.print("    {{\"p\": {d}, \"omega\": {d}, \"pass\": {}}}{s}\n", .{ p, w, dft_ok[i], comma });
        }
        try out.print("  ],\n  \"tqd_type1\": [\n", .{});
        for (tqd_reports, 0..) |r, i| {
            const comma: []const u8 = if (i + 1 < tqd_reports.len) "," else "";
            try out.print(
                "    {{\"p\": {d}, \"exact_level\": {d}, \"num_dirs\": {d}, \"max_gate_level\": {d}, \"pass\": {}}}{s}\n",
                .{ r.p, r.exact_level, r.num_dirs, r.max_gate_level, r.exact_reconstruction, comma },
            );
        }
        const st: []const u8 = if (all_pass) "PASS" else "FAIL";
        try out.print("  ],\n  \"status\": \"{s}\"\n}}\n", .{st});
    } else {
        const st: []const u8 = if (all_pass) "ALL PASS" else "FAIL";
        try out.print("Zig 0.17 Exact Clifford-Radon Verifier: {s}\n", .{st});
        for (tqd_reports) |r| {
            try out.print("  TQD Type-I p={d}: exact_level={d}, dirs={d}, max_gate_lvl={d}, ok={}\n", .{
                r.p, r.exact_level, r.num_dirs, r.max_gate_level, r.exact_reconstruction,
            });
        }
    }
    try out.flush();
    if (!all_pass) return error.VerificationFailed;
}
