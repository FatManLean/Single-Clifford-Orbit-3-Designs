# Mixed tests for odd squarefree dimensions

**Research note.** This settles the test-completeness question T2(i) in §4 of Claude's supplied research note under the definitions below. It gives a criterion for verifying a proposed state. Showing that a state passes the criterion is a separate existence problem. No claim of priority is made.

## Proposition

Let $d$ be odd and squarefree and use the cyclic Weyl system on $\mathbb C^d$ with its full unitary Clifford normalizer and arbitrary scalar phases. At each prime dividing $d$ allow independently either a line condition (including zero) or a fixed nonzero alternating product. Take every product of these local choices, with the orbit sums defined below. A unit vector generates a complex projective 3-design if and only if all these mixed sums equal their Haar averages.

## Why these tests are sufficient

Write $u=(a,b)$, $v=(c,h)$ and $[u,v]=bc-ah$. For modulus $d$, use $D_u=\omega^{ab/2}X^a Z^b$ with $\omega=\exp(2\pi i/d)$. Two is invertible. Put $f(u)=z^\dagger D_u z$ and $g(u,v)=f(u)f(v)f(-u-v)$.

1. Displacement invariance on three copies keeps precisely the basis triples $D_u\otimes D_v\otimes D_{-u-v}$. This follows by summing the conjugating characters. A Clifford induces a linear label map because conjugation respects multiplication modulo phases and additive maps are linear over the cyclic ring. Preserving the commutator forces determinant one. Conversely every determinant-one map preserves the Weyl multiplication and adjoint laws, so its relabeling gives a star automorphism of a full matrix algebra and is unitarily implemented. Any character phases cancel on a triple of sum zero. Consequently invariant operators have a basis of sums over simultaneous label-pair orbits.
2. By the Chinese remainder theorem the label-pair space and its acting group are products of the corresponding spaces and groups over $\mathbb F_p$ for $p\mid d$. In particular an arbitrary tuple of local determinant-one matrices lifts to a determinant-one matrix modulo $d$. Each global orbit is exactly a product of local orbits.
3. At one prime let $E_0$ indicate the zero pair. A local line indicator $L_{a,b}$ is one on pairs $(aw,bw)$ for $w\in\mathbb F_p^2$ and zero elsewhere, for $(a,b)\ne(0,0)$. Then $L_{a,b}-E_0$ indicates exactly one nonzero dependent orbit, since determinant-one matrices act transitively on nonzero vectors. The independent orbits have indicators $F_t$ of $[u,v]=t\ne0$ because the change between two ordered bases of equal determinant has determinant one. Thus $E_0$, all $L_{a,b}$ and all $F_t$ span all local orbit indicators. The zero-coefficient line sum counts $E_0$ with multiplicity $p^2$ and so supplies it. If using the archive's orbit-count vectors, a nonzero line has coefficients 1 and $p^2-1$ on its two orbits. Subtract the zero orbit and divide by $p^2-1$ to recover the nonzero orbit coefficient. Both conventions span the same space.
4. For each choice take the sum of $g(u,v)$ weighted by the product of these local indicators evaluated on the reductions of the global labels. Expand a product of local orbit indicators using step 3. By step 2, this expresses every individual global orbit sum as a linear combination of mixed sums. The targets are the corresponding averages for a **single Haar vector in dimension $d$**, without assuming a product state or multiplying local Haar targets. Therefore matching the mixed tests matches every invariant operator. Both the orbit moment and the Haar moment are invariant, so testing their difference against its adjoint proves equality. Necessity follows directly from invariance.

The argument also applies to the archive's convention $W_u\otimes W_v\otimes(W_u W_v)^\dagger$, since this differs from the displayed Weyl triple by a scalar constant on each orbit. The spanning argument is on coefficient vectors of orbit sums and uses the same convention for the tests and targets throughout.

## What changes at a prime power

Modulo 49 the pairs $((1,0),(0,7))$ and $((7,0),(0,1))$ have the same alternating product, but their first vectors have orders 49 and 7. The corresponding local fiber is not a single orbit. Neither the argument above nor this example establishes whether line tests alone suffice after restriction to the symmetric cube.

A fresh numerical evaluation of the supplied hybrid-test program at 49 with a different random seed (62016 in the run function) gave rank 14 for the lines with the constant included, 16 after adding the hybrid tests, and 16 for all orbit sums. This numerical rank comparison is evidence, not an exact rank certificate or an existence proof in dimension 49.
