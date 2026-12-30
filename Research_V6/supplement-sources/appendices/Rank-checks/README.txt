Rank near the quartic Clifford phase
====================================

Quartic-Rank-Transfer.tex is the manuscript source. Run pdflatex twice
with Latin Modern installed. The compiled text does not itself attach
the verification archive.

To check the numerical statements run

  python3 -B replay.py

Use Python 3.10 or later and GNU g++ with C++17 on a 64-bit system.
The program uses integers for every acceptance decision. It requires
no network, numerical libraries, or files outside the archive except
the interpreter and compiler. The two C++ helpers take an exclusive
upper bound. Use the bounds in replay.py to stay within the verified
integer ranges. For those inputs all factors are reduced before any
product could overflow signed 64 bits. The primality checks use a sieve
and independent trial division.

harm.py checks the positive highest Laurent coefficients by direct
enumeration. It uses centered triples with midpoint h and shifts plus
and minus a*v, with b times the cyclic difference vector as the other
coordinate. It groups phases by third and fourth differences, so that
all translations are covered. quick.py checks the two power sums and
the hypergeometric ratio for the indicated small primes. gaps.cpp is
the recurrence test and pair.cpp uses factorials independently. They
implement the sufficient test at the original quartic phase.
replay.log records the output. No script in this archive decides
existence of an exact design for every prime.
