# Proof and model conversion

Write Aᵢ and Bᵢ for the two input blocks in row i. A general slot computes U Vᵀ and also supplies its transpose. A square slot computes W Wᵀ. Each form is a scalar linear combination of the eight input blocks. The coefficient identities live on ordered pairs of formal input letters, before any scalar commutativity of the blocks.

The intake's `Gram42.Table.Scheme` indexes input letters by `Bool × Fin 4`, with false and true corresponding to columns 0 and 1. Its ten outputs are the four diagonals and six strict upper pairs in lexicographic order. The frozen `GramScheme` indexes a letter by row and column and checks all sixteen ordered outputs. Its forward and reverse readouts are independent, and its definition imposes no symmetry constraint on a candidate scheme.

## Upper table

Use four slots Dᵢ = Aᵢ Bᵢᵀ and six slots Pᵢⱼ = (Aᵢ + Bⱼ)(Aⱼ − Bᵢ)ᵀ for i < j. The squares are AᵢAᵢᵀ, BᵢBᵢᵀ, and Zᵢⱼ = (Bᵢ + Bⱼ)(Bᵢ + Bⱼ)ᵀ.

The diagonal uses its two coordinate squares. For i < j use
`Pᵢⱼ + Dᵢ − Dⱼᵀ + Zᵢⱼ − BᵢBᵢᵀ − BⱼBⱼᵀ`.
Expansion leaves exactly AᵢAⱼᵀ + BᵢBⱼᵀ. For the reversed output swap forward and reverse readout weights and keep the square weights. Transposition exchanges the two letters in each ordered word, so the reversed output has the required coefficient array. This also explains why the upper and diagonal outputs can specify the entire block matrix.

`Unified42.lean` transcribes this table directly over ℤ. The proposed kernel certificate checks all 1,024 ordered input/output coefficients in the frozen `GramScheme` using its existing reflected checker. It separately checks ternarity on all input and output weights. `GramScheme.ofInt` transports the certificate to the target field. There is no dependency on the intake's lower theorem or an assumed equivalence of Lean types.

## Lower bound

The lower half of `GramObstructions.C42.exactNoRoot` in the frozen source is applied directly to the same `GramScheme` type. The proof subtracts transposed words to remove every square, pads to nine general slots, and applies the compound and support obstruction through `frame42` and `noFrame`. The older eighteen-square witness plays no role in the new upper certificate. Nonsquareness of −1 excludes characteristic two because 1² = −1 there.

## Field sharpness

This written argument shows the nonsquare assumption cannot be dropped, with ℚ(i) as a characteristic-zero example. It works over any field of characteristic different from two with t² = −1.

Let eᵢ denote a row basis vector. For an edge i < j take the simple bivector `(eᵢ, −t eⱼ) ∧ (t eⱼ, eᵢ)` in the two-column coordinate order. The two diagonal alternating blocks are both t Eᵢⱼ, where Eᵢⱼ = eᵢeⱼᵀ − eⱼeᵢᵀ. The mixed block is Bᵢⱼ = eᵢeᵢᵀ − eⱼeⱼᵀ. Use the six edge slots at t, plus three slots at −t for the star edges through row 0. Subtraction on a doubled edge gives 2t times the pure paired target. Addition and division by two isolates its mixed block. For i,j away from the center, Bᵢⱼ = B₀ⱼ − B₀ᵢ, so subtract those isolated mixed contributions and divide by t to obtain the pure paired target on each other edge.

For every upper output use the resulting linear combination of general slots. Its residual coefficient matrix is symmetric, because antisymmetrization was matched. The diagonal output targets are already symmetric. Any symmetric matrix on the eight letters is a sum of square coefficient matrices: use the eight coordinate squares on its diagonal and the polarizations `(eₖ+eₗ)(eₖ+eₗ)ᵀ − eₖeₖᵀ − eₗeₗᵀ` for its off-diagonal entries. The same 36 forms serve every output with output-specific weights. Extend by transposition to the lower outputs. This gives a nine-general-product scheme in the all-output model and proves sharpness of the lower bound's field restriction. This appendix is a written derivation with independent exact arithmetic controls over Q(i), outside the Lean declarations.
