// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue

#![forbid(unsafe_code)]

use clifford_radon_rust::*;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let json_mode = args.iter().any(|a| a == "--json");

    // 1. Modulo-3 arithmetic phase transition table for primes p <= 43
    let primes = [2usize, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43];
    let mut mod3_records = Vec::new();
    for &p in &primes {
        let mod3 = p % 3;
        let (r_ab, omega_opt, dft_verified) = if mod3 == 1 {
            let (w, ls, la) = verify_dft3_collapse(p).expect("DFT-3 collapse");
            assert_eq!(ls, 3);
            assert_eq!(la, 3);
            (3usize, Some(w), true)
        } else {
            if p <= 11 {
                assert!(!check_ccz_3ancilla_solvable_exhaustive(p));
            }
            if p == 2 {
                verify_p2_4ancilla_radon().expect("p=2 4-ancilla Walsh-Radon");
            } else if p == 3 {
                verify_p3_4ancilla_cubic().expect("p=3 4-ancilla Z/9Z cubic");
            } else {
                verify_4ancilla_polarization(p).expect("4-ancilla polarization");
            }
            (4usize, None, false)
        };
        mod3_records.push((p, mod3, r_ab, 3usize, omega_opt, dft_verified));
    }

    // 2. Canonical Type-I TQD exact level p + 1 for p ∈ {2, 3, 5}
    let mut tqd_records = Vec::new();
    for &p in &[2usize, 3, 5] {
        let phi = tqd_type1_phase(p);
        let lvl = exact_clifford_level(&phi, p, 3);
        assert_eq!(lvl, p + 1);
        let (dirs, gates) = radon_decompose_eq119(&phi, p, 3);
        let max_gate_lvl = gates.iter().map(|fw| exact_clifford_level(fw, p, 1)).max().unwrap_or(0);
        assert!(max_gate_lvl <= p + 1);
        tqd_records.push((p, lvl, dirs.len() - 3, max_gate_lvl));
    }

    // 3. Else-Nayak 1D carry saturation at k = p (and 2-gon cancellation level p-1 at L=2)
    let mut carry_records = Vec::new();
    for &(p, len) in &[(2usize, 2usize), (2, 3), (3, 2), (3, 3), (5, 2), (5, 3)] {
        let (ls, lr) = verify_carry_spt(p, len).expect("carry SPT saturation");
        carry_records.push((p, len, ls, lr));
    }

    if json_mode {
        println!("{{");
        println!("  \"engine\": \"rust-1.94-forbid-unsafe\",");
        println!("  \"mod3_phase_transition\": [");
        for (idx, &(p, m3, rab, rnonab, wopt, dft)) in mod3_records.iter().enumerate() {
            let comma = if idx + 1 < mod3_records.len() { "," } else { "" };
            let w_str = match wopt {
                Some(w) => w.to_string(),
                None => "null".to_string(),
            };
            println!(
                "    {{\"p\": {p}, \"p_mod_3\": {m3}, \"r_ab_ccz\": {rab}, \"r_nonab_ccz\": {rnonab}, \"cube_root_omega\": {w_str}, \"dft3_verified\": {dft}}}{comma}"
            );
        }
        println!("  ],");
        println!("  \"tqd_type1_levels\": [");
        for (idx, &(p, lvl, anc, mgl)) in tqd_records.iter().enumerate() {
            let comma = if idx + 1 < tqd_records.len() { "," } else { "" };
            println!(
                "    {{\"p\": {p}, \"exact_level\": {lvl}, \"radon_ancillas\": {anc}, \"max_onsite_level\": {mgl}}}{comma}"
            );
        }
        println!("  ],");
        println!("  \"carry_spt_saturation\": [");
        for (idx, &(p, len, ls, lr)) in carry_records.iter().enumerate() {
            let comma = if idx + 1 < carry_records.len() { "," } else { "" };
            println!(
                "    {{\"p\": {p}, \"L\": {len}, \"segment_level\": {ls}, \"ring_level\": {lr}}}{comma}"
            );
        }
        println!("  ],");
        println!("  \"status\": \"PASS\"");
        println!("}}");
    } else {
        println!("Rust (#![forbid(unsafe_code)]) Clifford-Radon Verifier: ALL PASS");
        for &(p, m3, rab, rnonab, wopt, _) in &mod3_records {
            println!("  p={p:2} (mod 3 = {m3}): r_ab(CCZ_p) = {rab}, r_nonab(CCZ_p) = {rnonab}, omega = {wopt:?}");
        }
    }
}
