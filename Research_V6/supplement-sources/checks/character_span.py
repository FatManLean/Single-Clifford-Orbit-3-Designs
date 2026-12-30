"""Exact certificate replay for the five-character Clifford-orbit question.

Run python3 -B character_span.py (Python 3.10+, standard library only).
No downloads, numerical optimization or floating-point acceptance tests.
The mathematical argument is in Character-Span.pdf. Character notation:
z(0)=t, z(g^j)=a[j%3]+(-1)^j b. Coordinate order: t,a0,a1,a2,b,
then if needed the imaginary parts of a0,a1,a2,b. The phase fixes t real.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import isqrt


def require(ok):
    if not ok:
        raise ArithmeticError("certificate failed")


def labels(p, g):
    require(p % 6 == 1 and all(p % i for i in range(2, isqrt(p) + 1)))
    lab = [0]*p
    x = 1
    for j in range(p-1):
        require(x and not lab[x])
        lab[x] = 1 + j%6
        x = x*g % p
    require(x == 1)
    return lab


def representatives(p):
    # Reordering (1,s,-1-s) and scaling the entire triple preserve R.
    reps, seen = [], set()
    for s in range(1, p-1):
        if s not in seen:
            reps.append(s)
            for i, j in permutations((1, s, -1-s), 2):
                seen.add(j*pow(i, -1, p) % p)
    require(seen == set(range(1, p-1)))
    return reps


def histogram(p, lab, s):
    # B = A + r*(1,s,-1-s). Given A[0]=i,A[1]=j, solve for A[2].
    # For r!=0, count r=1 and restore all scalings via the six log classes.
    u = pow(1+s, -1, p)
    offset = (1+s+s*s)*u % p
    diag, unit = Counter(), Counter()
    for i in range(p):
        x, X = lab[i], lab[(i+1) % p]
        for j in range(p):
            y = lab[j]
            k = (i+s*j)*u % p
            diag[x, y, lab[k]] += 1
            k = (k+offset) % p
            unit[x, y, lab[k], X, lab[(j+s) % p], lab[(k-1-s) % p]] += 1
    C = Counter({a+a:n for a,n in diag.items()})
    for q in range(6):
        rot = [0]+[1+(j+q)%6 for j in range(6)]
        for (a,b,c,d,e,f), n in unit.items():
            C[rot[a],rot[b],rot[c],rot[d],rot[e],rot[f]] += n*((p-1)//6)
    require(sum(C.values()) == p**3)
    return C


# A monomial is (sorted unbarred indices, sorted barred indices).
# The coordinates indexed 0..4 are treated as complex indeterminates here.
def product_poly(A, B):
    out = Counter()
    for (a,b),m in A.items():
        for (c,d),n in B.items():
            out[tuple(sorted(a+c)),tuple(sorted(b+d))] += m*n
    return out


def cube(P):
    return product_poly(product_poly(P,P),P)


def expand(C):
    options = [[(0,1)]] + [[(1+j%3,1),(4,(-1)**j)] for j in range(6)]
    triples = {}
    for t in product(range(7), repeat=3):
        T = Counter()
        for (a,m),(b,n),(c,r) in product(*(options[i] for i in t)):
            T[tuple(sorted((a,b,c)))] += m*n*r
        triples[t] = T
    P = Counter()
    for t,w in C.items():
        if not w:
            continue
        for a,m in triples[t[:3]].items():
            for b,n in triples[t[3:]].items():
                P[a,b] += w*m*n
    return P


def norm(p):
    return {((j,),(j,)):c for j,c in enumerate([1]+[(p-1)//3]*3+[p-1])}


def obstruction(p, g, denominator, weights):
    lab = labels(p,g)
    reps = representatives(p)
    require(len(weights) == len(reps) and denominator > 0)
    # Combine relations before expanding. Counter.update retains negative counts.
    C = Counter()
    for s, w in zip(reps, weights):
        if w:
            for t,n in histogram(p,lab,s).items():
                C[t] += w*n
    R = expand(C)
    N3 = cube(norm(p))
    # G = sum_{i<j}|a_i-a_j|^2 + 9|b|^2
    G = {((i,),(j,)): (2 if i==j else -1) for i in (1,2,3) for j in (1,2,3)}
    G[(4,),(4,)] = 9
    G3 = cube(G)
    for key in set(R) | set(N3) | set(G3):
        require((p+2)*R[key] - 3*sum(weights)*N3[key] == denominator*G3[key])
    # Isotropic ratio and the explicit lower bound for span{delta, constant}.
    require(any((1+s+s*s)%p == 0 for s in reps))
    require(p >= 271 and (F(2,3)**3-F(1,16))**2 > F(3,p+2))
    print("PASS", p, "NO in the complex span,", len(reps), "ratio classes, exact identity",flush=True)


def value_gradient(P, t, active, degree):
    # Compute real value and real derivatives using Gaussian integers.
    z = [(t[0],0)] + [(t[j], t[j+4] if len(t)>5 else 0) for j in range(1,5)]
    val, grad = 0, [0]*len(t)
    for (i,j), coeff in P.items():
        if not coeff:
            continue
        require(len(i)+len(j)==degree)
        factors = [z[k] for k in i] + [(z[k][0],-z[k][1]) for k in j]
        for skip in range(-1, degree):
            a,b = coeff,0
            for l,(u,v) in enumerate(factors):
                if l!=skip:
                    a,b = a*u-b*v,a*v+b*u
            if skip==-1:
                val += a
            else:
                k = (i+j)[skip]
                grad[k] += a
                if k and len(t)>5:
                    grad[k+4] += -b if skip<len(i) else b
    return F(val,SCALE**degree),[F(grad[k],SCALE**(degree-1)) for k in active]


def inverse(J):
    m = len(J)
    A = [row+[F(i==j) for j in range(m)] for i,row in enumerate(J)]
    for k in range(m):
        r = next(i for i in range(k,m) if A[i][k])
        A[k], A[r] = A[r], A[k]
        A[k] = [x/A[k][k] for x in A[k]]
        for i in range(m):
            if i!=k:
                A[i] = [x-A[i][k]*y for x,y in zip(A[i],A[k])]
    require(all(A[i][j]==(i==j) for i in range(m) for j in range(m)))
    return [row[m:] for row in A]


SCALE = 10**28
RHO = F(1,10**14)


def existence(p, g, active, t):
    lab = labels(p,g)
    reps = representatives(p)
    m = len(active)
    require(len(t) in (5,9) and m == len(set(active)) == len(reps)+1)
    require(all(0 <= j < len(t) for j in active))
    # On the box, each real coordinate changes by at most RHO.
    # This triangle inequality guarantees |z_x| <= 1 throughout.
    bounds = [F(abs(x),SCALE)+RHO for x in t] + [F(0)]*4
    require(bounds[0]<=1 and all(bounds[j]+bounds[4]+bounds[j+4]+bounds[8]<=1
                                 for j in range(1,4)))
    v,r = value_gradient(norm(p), t, active, 2)
    f, J = [v-1], [r]
    for s in reps:
        P = expand(histogram(p,lab,s))
        v,r = value_gradient(P, t, active, 6)
        f.append((p+2)*v-3)
        J.append([(p+2)*x for x in r])
    C = inverse(J)
    motion = max(abs(sum(x*y for x,y in zip(row,f))) for row in C)
    H = 30*16*(p+2)*p**3
    contraction = max(sum(map(abs,row)) for row in C)*H*RHO
    require(motion <= RHO/4 and contraction < F(1,2))
    print("PASS",p,"YES in the", "real" if len(t)==5 else "complex",
          "span,",len(reps),"ratio classes, motion/radius and contraction below",
          F((motion*10**10//RHO)+1,10**10), F((contraction*10**10//1)+1,10**10),flush=True)


# Each record consists of primitive root, free indices and center numerators.
CENTERS = {
    7: (3, [1, 2, 4], [1811208891809595877830929567, 2227779697384250247203005972, -944430844552637665514221422, -2568123993855627174021094561, -3459747019994288558815986776]),
    13: (2, [1, 2, 3, 4], [768134635666106596607605184, 1202705798225614831572327493, -1722607912822775283494943931, -2277325383323597407620770447, -2254802440380487306518523121]),
    19: (2, [0, 1, 2, 3, 4], [-1818072016891336591000268104, 306547893822586131209665503, -421962860185081515323412476, -2226381967773974994204741976, -1904990646569719690095907687]),
    31: (3, [0, 1, 3, 4, 5, 6, 8], [-778043162416304782189264088, 263323645266804544502760719, -593743250292556798419774111, -1522516530602453686671065598, -1231791026382389576606023100, 1233029797992433329691707942, 164349894644489972313541015, 793673351159949469479926165, -395946019629991531163919766]),
    37: (2, [0, 1, 3, 4, 5, 6, 7, 8], [3590240725468187336211595321, 1745499618359314293426708860, 135020730913033397413425263, -695791256032572500184930915, -374162128013836596403746456, -650659490614537641523694460, -826604089862944003487674090, 1418417759075045459057379374, -239111582164084318559154950]),
    43: (3, [0, 1, 2, 3, 4, 5, 6, 7, 8], [-1027657159456030562201226283, 243338174290004609330807350, 1336377885888608389951905768, -31007032848457898282319884, 1089907553259785903459145048, 1103611050933636606895609126, 629012164293075048540896158, 35537058965688377897889088, 119401554262674519946011343]),
}

# Primitive root, positive denominator and signed integer row multipliers.
OBSTRUCTIONS = {
    271: (6, 959870870389863615923300934819089280, [
        -3991019267308222221522177497606, -2696435059041813297107318731221, -3938500528608551402584071046380,
        -14289862680707288512187094650016, 15663815007880864160112477367741, 2119319252385120370003341102706,
        -4142427145329610033949012537199, 0, 15075131509255808435862221281015,
        19585006415537160941451315251079, 432747108428961063634311408728, -5824025215879564931193335312903,
        9007187022484387877938824814573, 3718090781339031532365817781608, 6221731576849671884582435777730,
        12275101451119513399367153966234, 2534155533570522869552885610517, 21438740814631084483284279878466,
        -714974257347091836972155666843, -15075131509255808435862221281015, -15044558820196344449711964461284,
        2194308474313010205563158011873, 0, 1263075052360579355032709862605,
        5872900747898084817601588940961, 7139717709192850195440490466111, 16579351972809665806656707647850,
        8413735908807643780851460995281, -4446236858965402301778199364275, -4416401936469371623015973021022,
        -11836322663003396836731118249362, -16621022455869250346492502457672, 7077595670107611582677772733130,
        -4121384844807226607837706835295, -2094724913357614908640658731493, -19164106783253751880799017759426,
        13959828722231010386830702745564, -2805231362160932884795490757907, -2110367796270839456286513024137,
        -18500925516208760865352963576402, -15465113730740067891881172320983, 21510449674167022120087957661120,
        0, -3394264694822415332173547599663, -11542511163932611044143250640946,
        -9846441201833668167880147781842,
    ]),
    313: (10, 53184981729775187880971568971105280629760, [
        267123111371762509178076302532723467, 0, 183380349686696850891566151934636757,
        -121820940566842100756296342694819201, -190219194367041766968129224949968820, 110311243564650937098899209518222102,
        0, 0, 215704540001242746659888226361086797,
        222366974820216169236481367613144513, -177366333829419803376750651336544554, -410915663712408155364786380550788367,
        37851990613048741555556493386753489, 201294723891632318151559781490313006, -32490231456240383844061786672703839,
        -386896682980731825523056738308669177, -144257689659798139862099857755091433, -73067707227879264448238712290949402,
        50335199463039006408651473764584954, -92406304433188979462948296274921611, -61822092784094545858781492528537465,
        86740795084243096252189549377509290, -61900092866755816752676131271205279, 0,
        -354582696200234942512368140178044747, -146087014716575754352295204315945858, -210183203805222660080785856640091014,
        159920454888517641640873349878023147, 79907950802390829869230015431746718, -26700755832637979972305437609379167,
        -31983506567644829150915752395062317, 0, 255155246905692363411136472654559928,
        102049165515708409791849639338362885, -93208556244960779987351012464518608, 106733184443529090601633970223965758,
        0, 188299292254202961716391033330336471, 505390360216797832696781528521707423,
        -137846143605684131351775568956175328, 417487303613821672002083915941636874, -139743711719571583737814360458854425,
        590458422175916972720311915990420926, -199728370291119241500804647834604332, 0,
        157179149890655247656742479598152081, 62134748803096106108598330297157485, -85391706510069203359638359930288227,
        -156785121858305843559555661096326260, -155197640545355981308186298709580995, 0,
        -34104041638372831214447729418030348, -475118804586704959342431562543943297,
    ]),
}

if __name__ == "__main__":
    for p, args in CENTERS.items():
        existence(p, *args)
    for p, args in OBSTRUCTIONS.items():
        obstruction(p, *args)
    print("All eight exact checks passed.")

