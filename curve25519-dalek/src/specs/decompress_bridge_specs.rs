//! Editable bridge specs for the Edwards `decompress` proof: the
//! Montgomery↔Edwards birational map.
//!
//! These two `open spec fn`s were relocated here (verbatim) from
//! `edwards_specs.rs` / `montgomery_specs.rs` so the `--no-bridge-specs`
//! difficulty rung can strip them and have the agent reconstruct them. They
//! are re-exported from their original modules (`pub use`), so every existing
//! consumer — including the ~30 glob importers of `edwards_specs::*` /
//! `montgomery_specs::*` — keeps resolving them unchanged.
//!
//! Soundness for the rung does NOT come from these being private (they are
//! shared, load-bearing vocabulary): `montgomery_to_edwards_affine` sits in the
//! FROZEN postcondition of `MontgomeryPoint::to_edwards` (montgomery.rs), whose
//! proof stays frozen and therefore PINS any reconstruction to the honest map.
#[allow(unused_imports)]
use super::edwards_specs::{edwards_decompress_from_y_and_sign, edwards_identity};
#[allow(unused_imports)]
use super::field_specs::{field_add, field_inv, field_mul, field_square, field_sub};
use vstd::prelude::*;

verus! {

/// Map Montgomery u to Edwards affine y via y = (u-1)/(u+1).
/// Recommends u != -1 to avoid division by zero.
pub open spec fn edwards_y_from_montgomery_u(u: nat) -> nat
    recommends
        u != field_sub(0, 1),
{
    let denom = field_add(u, 1);
    let numerator = field_sub(u, 1);
    field_mul(numerator, field_inv(denom))
}

/// Spec for Montgomery-to-Edwards conversion with sign bit selection.
///
/// Converts Montgomery u-coordinate to Edwards affine (x, y) via:
/// 1. Birational map: y = (u-1)/(u+1)
/// 2. Decompression: recover x from y with given sign_bit
///
/// **Sign normalisation when y² = 1:** In this case x = 0, so x is even and
/// the only valid sign is 0. The exec code (`to_edwards` in montgomery.rs)
/// naturally produces sign 0 because negating 0 is a no-op. We mirror that
/// here by forcing `effective_sign = 0`.
///
/// Returns identity (0, 1) on failure (u = -1 or invalid y).
pub open spec fn montgomery_to_edwards_affine(u: nat, sign_bit: u8) -> (nat, nat) {
    if u == field_sub(0, 1) {
        // u = -1: birational map has zero denominator
        edwards_identity()
    } else {
        let y = edwards_y_from_montgomery_u(u);
        // y² = 1 ⟹ x = 0 ⟹ sign must be 0 (see doc comment above).
        let effective_sign = if field_square(y) == 1 {
            0u8
        } else {
            sign_bit
        };
        match edwards_decompress_from_y_and_sign(y, effective_sign) {
            Some(P) => P,
            None => edwards_identity(),
        }
    }
}

} // verus!
