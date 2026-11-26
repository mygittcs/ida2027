# Proposition 1: a detailed mathematical proof

This is a conventional mathematical proof, not a claim that the whole proposition has been verified in Lean. For precision, let 0 < α < 1, p = 1 − α, and σ > 0. Assume the score S = μ + σZ has EZ = 0, EZ² = 1, EZ³ = γ and EZ⁴ = κ < ∞. Let F be the continuous CDF of Z, with density φ continuous at c and q = F⁻¹(p), and φ(q) > 0. Define the sample variance with divisor n; using n − 1 gives the same limits. Take the empirical quantile to be the order statistic of rank kₙ = ⌈np⌉. More generally, kₙ = np + o(√n) gives the same result.

## Borrowed threshold

Write Aₙ = n⁻¹∑Zᵢ, Bₙ = n⁻¹∑Zᵢ², and Vₙ = Bₙ − Aₙ². In standardized units the threshold is Tₙ = Aₙ + c√Vₙ. The strong law gives Aₙ → 0 and Bₙ → 1 almost surely. Since EZ² and EZ⁴ are finite, the ordinary CLT separately gives Aₙ = Oₚ(n⁻¹ᐟ²) and Bₙ − 1 = Oₚ(n⁻¹ᐟ²). Consequently Vₙ − 1 = Oₚ(n⁻¹ᐟ²), and the identity √Vₙ − 1 = (Vₙ − 1)/(√Vₙ + 1) gives √Vₙ − 1 = Oₚ(n⁻¹ᐟ²).

The following exact identity holds whenever Vₙ ≥ 0:

    Tₙ − c = Aₙ + (c/2)(Bₙ − 1)
             − (c/2)[Aₙ² + (√Vₙ − 1)²].

The final bracket is Oₚ(n⁻¹), so

    √n(Tₙ − c) = n⁻¹ᐟ² ∑ᵢ ψ(Zᵢ) + oₚ(1),
    ψ(z) = z + (c/2)(z² − 1).

The influence function has zero mean and finite variance

    v = Eψ(Z)² = 1 + cγ + (c²/4)(κ − 1).

The i.i.d. CLT and Slutsky's theorem therefore give √n(Tₙ − c) ⇒ N(0,v), including the degenerate case v = 0. Differentiability of F at c yields F(c + h) = F(c) + φ(c)h + o(h). Because Tₙ → c in probability and √n(Tₙ − c) is tight,

    √n[(1 − F(Tₙ)) − (1 − F(c))]
      = −φ(c)√n(Tₙ − c) + oₚ(1)
      ⇒ N(0, φ(c)²v).

For the original score, the sample threshold is μ + σTₙ, and its achieved false-alarm rate is exactly 1 − F(Tₙ), so the result is unchanged.

## Empirical quantile

The probability integral transform gives Uᵢ = F(Zᵢ) i.i.d. uniform on (0,1). As F is nondecreasing, F(Z₍ₖₙ₎) = U₍ₖₙ₎ almost surely. The latter has Beta(kₙ,n + 1 − kₙ) distribution. To see its limiting distribution directly, let Eᵢ be i.i.d. unit exponentials. The uniform order statistic has the same law as

    G₁ₙ/(G₁ₙ + G₂ₙ),
    G₁ₙ = ∑ᵢ₌₁ᵏⁿ Eᵢ,   G₂ₙ = ∑ᵢ₌ₖⁿ₊₁ⁿ⁺¹ Eᵢ.

The two sums are independent. Since kₙ/n → p and (n + 1 − kₙ)/n → 1 − p, the CLT and independence give joint convergence of ((G₁ₙ − kₙ)/√n, (G₂ₙ − (n + 1 − kₙ))/√n) to independent centered normals with variances p and 1 − p. Applying the delta method to x/(x + y), and using kₙ − np = o(√n), yields

    √n(U₍ₖₙ₎ − p) ⇒ N(0,p(1 − p)).

Thus √n[(1 − F(Z₍ₖₙ₎)) − α] has the same centered normal limit; changing its sign does not change that distribution. The density at q is not needed for this exact order-statistic argument, but ensures the usual local quantile regularity. For an interpolated sample percentile between adjacent central order statistics, their uniform spacing is Oₚ(1/n); monotonicity of F then bounds the difference in achieved rates by this spacing, so the same √n limit holds.

## Lean status

`PaperProposition1.lean`, theorem `paper_proposition1_original_units`, now checks both limits in the original score units with sample size indexed by n. The formalization includes the linearly interpolated percentile and the n−1 sample standard deviation; see `README.md` for its precise assumptions and finite-sample conventions. This document gives the conventional mathematical explanation and is not itself a Lean proof.
