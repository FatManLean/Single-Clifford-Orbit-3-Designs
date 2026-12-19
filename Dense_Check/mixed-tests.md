# Mixed tests for odd squarefree dimensions

**Question.** In odd squarefree dimension, do independent choices of line tests (including the zero pair) and determinant fibers at each prime factor determine the third moment? Yes. The proof below gives a criterion for a proposed state. Existence of a state that passes it is a separate problem. The [provenance record](PROVENANCE.md) includes the original question.

## Proposition

Let $d$ be odd and squarefree and use the cyclic Weyl system on $\mathbb C^d$ with its full unitary Clifford normalizer and arbitrary scalar phases. At each prime dividing $d$ allow independently a zero-pair indicator, a line indicator or an indicator of a fixed nonzero alternating product. Take every product of these local choices, with the orbit sums defined below. A unit vector generates a complex projective 3-design if and only if all these mixed sums equal their Haar averages.

## Why these tests are sufficient

Write $u=(a,b)$, $v=(c,h)$ and $[u,v]=bc-ah$. For modulus $d$, use $D_u=\omega^{ab/2}X^a Z^b$ with $\omega=\exp(2\pi i/d)$. Two is invertible. Put $f(u)=z^\dagger D_u z$ and $g(u,v)=f(u)f(v)f(-u-v)$.

1. Displacement invariance on three copies keeps precisely the basis triples $D_u\otimes D_v\otimes D_{-u-v}$. This follows by summing the conjugating characters. A Clifford induces a linear label map because conjugation respects multiplication modulo phases and additive maps are linear over the cyclic ring. Preserving the commutator forces determinant one. Conversely every determinant-one map preserves the Weyl multiplication and adjoint laws, so its relabeling gives a star automorphism of a full matrix algebra and is unitarily implemented. Any character phases cancel on a triple of sum zero. Consequently invariant operators have a basis of sums over simultaneous label-pair orbits.
2. By the Chinese remainder theorem the label-pair space and its acting group are products of the corresponding spaces and groups over $\mathbb F_p$ for $p\mid d$. In particular an arbitrary tuple of local determinant-one matrices lifts to a determinant-one matrix modulo $d$. Each global orbit is exactly a product of local orbits.
3. At one prime let $E_0$ indicate the zero pair. A local line indicator $L_{a,b}$ is one on pairs $(aw,bw)$ for $w\in\mathbb F_p^2$ and zero elsewhere, for $(a,b)\ne(0,0)$. Then $L_{a,b}-E_0$ indicates exactly one nonzero dependent orbit, since determinant-one matrices act transitively on nonzero vectors. The independent orbits have indicators $F_t$ of $[u,v]=t\ne0$ because the change between two ordered bases of equal determinant has determinant one. Thus $E_0$, all $L_{a,b}$ and all $F_t$ span all local orbit indicators. The zero-coefficient line sum counts $E_0$ with multiplicity $p^2$ and so supplies it. The numerical programs instead weight the two **orbit sums** by their line multiplicities, $1$ and $p^2-1$. Subtracting the zero-pair term and dividing by $p^2-1$ then recovers the nonzero orbit sum. The two conventions span the same space at a prime.
4. For each choice take the sum of $g(u,v)$ weighted by the product of these local indicators evaluated on the reductions of the global labels. Expand a product of local orbit indicators using step 3. By step 2, this expresses every individual global orbit sum as a linear combination of mixed sums. The targets are the corresponding averages for a **single Haar vector in dimension $d$**, without assuming a product state or multiplying local Haar targets. Therefore matching the mixed tests matches every invariant operator. Both the orbit moment and the Haar moment are invariant, so testing their difference against its adjoint proves equality. Necessity follows directly from invariance.

The argument also applies to the convention used in [the numerical code](hybrid49/ope_fast.py), $W_u\otimes W_v\otimes(W_u W_v)^\dagger$, where $W_{(a,b)}=X^aZ^b$. This differs from the displayed Weyl triple by a scalar constant on each orbit. The spanning argument is on coefficient vectors of orbit sums and uses the same convention for the tests and targets throughout.

## What changes at a prime power

Modulo 49 the pairs $((1,0),(0,7))$ and $((7,0),(0,1))$ have the same alternating product, but their first vectors have orders 49 and 7. The corresponding local fiber is not a single orbit. Neither the argument above nor this example establishes whether line tests alone suffice after restriction to the symmetric cube.

## A numerical check at $d=49$

The [replay instructions](hybrid49/README.md) describe the original programs, dependencies, sample size and tolerances. Run the following command from the repository root.

~~~sh
python3 -B Dense_Check/hybrid49/replay49.py
~~~

At run seed 62016, each family includes the constant column. The sampled rank was 14 for lines and remained 14 after adding ordinary fibers. Adding hybrid indicators raised it to 16, matching the rank for all orbit sums. A hybrid fixes the alternating product modulo 49 and constrains the row space of the pair matrix modulo 7 to lie in a chosen line. These ranks are floating-point observations. They prove neither exact rank nor existence of a 3-design in dimension 49.
