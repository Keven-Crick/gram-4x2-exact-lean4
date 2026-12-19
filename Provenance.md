# Internal provenance and attribution

- Lower proof source: frozen lower-proof package (`bc7eaf91`). The saturation, partner, and cut arguments were developed independently and concurrently. The later `ConnectedSupport` development followed receipt of excerpts. That chronology precludes a blanket independent-development claim for the entire frozen chain. The unified package copies the lower modules verbatim. It does not use the external intake's lower proof as a Lean dependency.
- Upper witness source: Keven Crick, external-intake `gram42-prize-a1/Gram42`, 19 December 2026, Apache-2.0. See `Gram42.lean`, `Gram42.Table.ten` and the input `Proof.md`. The signs, three product families and lexicographic six-edge order are retained in the all-output transcription. The input reports independent coefficient checks, which do not verify the new Lean transcription.
- Independent desk audit records verified the signature comparison, field dichotomy (`-1` non-square vs. `Q(i)` nine-product sharpness controls), and prior-art boundaries; the Lean theorem `exactNoRootWith14` directly formalizes the general infinite non-square `-1` field scope.
- Credit Keven Crick's original GramObstructions framework and (10,18) scheme separately from the new upper table. Credit the lab frontier frozen lower proof and the related separately submitted argument with the chronology above.

## References

- Kisu Yang, *A Faster Algorithm and a Lower Bound for Multiplying a Real Matrix by Its Transpose*, §4.1 and §4.3. Skew reduction and signature method. Adapting Yang's signature method with `I_2` gives the rectangular lower bound `>= 9` at `4 x 2` (so the contribution here is the sharp `+1` step from 9 to 10). Yang's published 17 bound is for the square grid. [arXiv:2612.24224v1](https://arxiv.org/abs/2612.24224v1)
- Kirill Khoruzhii, Patrick Gelß and Sebastian Pokutta, *Faster Algorithms for Structured Matrix Multiplication via Flip Graph Search*, Fig. 2. Separate 3 × 3 construction. [arXiv:2511.10786v2](https://arxiv.org/abs/2511.10786v2)
- Hashimoto, rectangular SYRK, Table 1 and Theorem 4.2 in Hashimoto's mixed rectangular SYRK setting. The mixed model has triangular recursive products and separate accounting. [Zenodo 24715241](https://doi.org/10.5281/zenodo.24715241)
- Dumas, Pernet and Sedoglavic, transpose multiplication and the field distinction in a separate block model. [arXiv:2001.04109v4](https://arxiv.org/abs/2001.04109v4)
- Abo and Wan, systems of skew forms, and Daleo, Hauenstein and Oeding, secant varieties. General Segre–Grassmann context. [LAA](https://doi.org/10.1016/j.laa.2013.06.037) [arXiv:1408.2105](https://arxiv.org/abs/1408.2105)
- The compound identities use the quadratic Plücker relations and Cauchy–Binet. The spanning-tree description uses the graphic matroid of the complete graph on four vertices.
