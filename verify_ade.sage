# Native SageMath verification script.
# Run: sage verify_ade.sage
# Uses explicit simple-reflection closure, Sage root-system cross-checks,
# matrices over ZZ and integer Smith forms.  Expected tables are assertions
# only: roots, graph edges, cliques and matrix entries are generated first.
from collections import Counter, deque
from itertools import product
import json

def choose(n, k):
    return ZZ(binomial(n, k)) if 0 <= k <= n else ZZ(0)

def cliques(adj, n):
    out = [ZZ(0)]*(n+1)
    def visit(size, candidates):
        assert size <= n
        out[size] += 1
        while candidates:
            i = min(candidates)
            candidates.remove(i)
            visit(size+1, candidates.intersection(adj[i]))
    visit(0, set(range(len(adj))))
    return out

def reflection_closure(C):
    """All roots from the Weyl orbits of the simple roots, without tables."""
    n = C.nrows()
    simple = [tuple(ZZ(i == j) for j in range(n)) for i in range(n)]
    found = set(simple)
    pending = deque(simple)
    while pending:
        a = pending.popleft()
        for i in range(n):
            b = list(a)
            b[i] -= sum(C[i,j]*a[j] for j in range(n))
            b = tuple(b)
            if b not in found:
                found.add(b)
                pending.append(b)
    positive = sorted(a for a in found if min(a) >= 0)
    assert len(found) == 2*len(positive)
    assert all(tuple(-x for x in a) in found for a in positive)
    return positive

def native_roots(kind, n):
    L = RootSystem([kind, n]).root_lattice()
    indices = list(L.index_set())
    native_positive = sorted(tuple(ZZ(r.monomial_coefficients().get(i, 0))
                                  for i in indices) for r in L.positive_roots())
    C = matrix(ZZ, CartanMatrix([kind, n]))
    assert C.is_symmetric() and C.is_positive_definite()
    positives = reflection_closure(C)
    assert positives == native_positive
    edges = [(i,j) for i in range(n) for j in range(i+1,n) if C[i,j] == -1]
    assert len(edges) == n-1
    for a in positives:
        v = vector(ZZ, a)
        assert v*C*v == 2
    return positives, C, edges

def euler_counts(positive, n, edges, directions):
    E = identity_matrix(ZZ,n)
    for (i,j), flip in zip(edges,directions):
        E[j,i] = -1 if flip else 0
        E[i,j] = 0 if flip else -1
    vectors = [vector(ZZ,a) for a in positive]
    images = [E*v for v in vectors]
    adj = [set() for a in positive]
    for i in range(len(positive)):
        for j in range(i):
            if vectors[i]*images[j] == 0 and vectors[j]*images[i] == 0:
                adj[i].add(j)
                adj[j].add(i)
    return cliques(adj,n)

def face_counts(positive,n,edges):
    neighbors = [set() for i in range(n)]
    for i,j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    colors = {0:0}
    queue = deque([0])
    while queue:
        i = queue.popleft()
        for j in neighbors[i]:
            if j not in colors:
                colors[j] = 1-colors[i]
                queue.append(j)
            assert colors[j] != colors[i]
    assert len(colors) == n
    negative = [tuple(-ZZ(i==j) for j in range(n)) for i in range(n)]
    root_list = negative + positive
    index = {a:i for i,a in enumerate(root_list)}
    def sigma(a,i):
        if a in negative and a != negative[i]:
            return a
        b = list(a)
        b[i] = -a[i] + sum(a[j] for j in neighbors[i])
        return tuple(b)
    tau = []
    for color in (0,1):
        row = []
        for a in root_list:
            for i in range(n):
                if colors[i] == color:
                    a = sigma(a,i)
            row.append(index[a])
        tau.append(row)
        assert all(row[row[i]] == i for i in range(len(row)))
    words = []
    for start in range(len(root_list)):
        queue = deque([(start,())])
        seen = {start}
        while queue:
            i,word = queue.popleft()
            if i < n:
                words.append((i,word))
                break
            for c in (0,1):
                j = tau[c][i]
                if j not in seen:
                    seen.add(j)
                    queue.append((j,word+(c,)))
        else:
            raise AssertionError('A tau orbit misses the negative simple roots')
    def degree(a,b):
        i,word = words[a]
        for c in word:
            b = tau[c][b]
        return max(0,root_list[b][i])
    adj = [set() for a in root_list]
    for i in range(len(root_list)):
        for j in range(i):
            dij,dji = degree(i,j),degree(j,i)
            assert dij == dji
            if dij == 0:
                adj[i].add(j)
                adj[j].add(i)
    return cliques(adj,n)

def expected_b(kind,n):
    if kind == 'E':
        a = {6:[1,36,108,72],7:[1,63,315,336,63],8:[1,120,945,1575,675]}[n]
        return list(map(ZZ,a))+[ZZ(0)]*(n+1-len(a))
    if kind == 'A':
        return [choose(n+1,2*d)*catalan_number(d) for d in range(n+1)]
    def ratio(a,den):
        if min(den) < 0:
            return ZZ(0)
        quotient,remainder = divmod(factorial(a),prod(factorial(x) for x in den))
        assert remainder == 0
        return ZZ(quotient)
    return [ratio(n,[n-2*d,d,d])+ratio(n-1,[n-2*d+2,d-2,d-1])
            for d in range(n+1)]

def factors(diag):
    vals = {}
    for d in diag:
        for p,e in factor(d):
            vals.setdefault(p,[]).append(e)
    ans = [ZZ(1)]*len(diag)
    for p,es in vals.items():
        for i,e in enumerate([0]*(len(ans)-len(es))+sorted(es)):
            ans[i] *= p**e
    return ans

def squarefree_product(a,b):
    out = Counter()
    for s,x in a.items():
        for t,y in b.items():
            if not s&t:
                out[s|t] += x*y
    return {s:ZZ(x) for s,x in out.items() if x}

def smith_block(q,ell):
    size = 2**q
    A = matrix(ZZ,size,size,0)
    N = matrix(ZZ,size,size,0)
    Phi = matrix(ZZ,size,size,0)
    images = []
    for i in range(q):
        image = {2**i:ZZ(1)}
        for j in range(i):
            image = squarefree_product(image,{0:ZZ(1),2**j:-ZZ(ell)})
        images.append(image)
    for s in range(size):
        missing = size-1-s
        u = missing
        while u:
            A[s|u,s] = (-ell)**sum(ZZ(u).digits(2))
            u = (u-1)&missing
        substituted = {0:ZZ(1)}
        for i in range(q):
            if not s&(2**i):
                N[s|2**i,s] = 1
            else:
                substituted = squarefree_product(substituted,images[i])
        for t,a in substituted.items():
            Phi[t,s] = a
    assert all(Phi[i,i] == 1 for i in range(size))
    assert all(Phi[i,j] == 0 for i in range(size) for j in range(i+1,size))
    assert A*Phi == -ell*Phi*N
    D,U,V = A.smith_form(transformation=True)
    assert U*A*V == D
    assert abs(U.det()) == abs(V.det()) == 1
    assert all(D[i,j] == 0 for i in range(size) for j in range(size) if i != j)
    actual = sorted(abs(D[i,i]) for i in range(size) if D[i,i])
    assert all(actual[i+1] % actual[i] == 0 for i in range(len(actual)-1))
    raw = []
    for k in range(1,q+1):
        t = min(k,q-k+1)
        for i in range(t):
            raw.extend([ell*(t-i)]*int(choose(q,i)-choose(q,i-1)))
    assert actual == factors(raw)
    return {'rank':len(actual),'smith':{str(a):int(b) for a,b in Counter(actual).items()}}

def boolean_multiplicity(r,j):
    if r % 2 == 0:
        return 2*choose(r,r//2-j) if 1 <= j <= r//2 else ZZ(0)
    return choose(r+1,(r+1)//2-j) if 1 <= j <= (r+1)//2 else ZZ(0)

def torsion_multiplicities(n,b):
    """Both the compressed and uncompressed integer diagonal formulas."""
    compressed = [Counter(),Counter()]
    levels = [Counter(),Counter()]
    core = [ZZ(0),ZZ(0)]
    kernels = [ZZ(0),ZZ(0)]
    for d in range(n+1):
        for s in range(n-d+1):
            copies = b[d]*choose(n-d,s)*2**s
            r = n-d-s
            rho = (d+s) % 2
            nu = 1-rho
            core[rho] += copies*2**r
            kernels[rho] += copies*choose(r,r//2)
            for j in range(1,(r+1)//2+1):
                compressed[nu][j] += copies*boolean_multiplicity(r,j)
            for k in range(1,r+1):
                t = min(k,r-k+1)
                for i in range(t):
                    levels[nu][t-i] += copies*(choose(r,i)-choose(r,i-1))
    compressed = [{j:a for j,a in row.items() if a} for row in compressed]
    levels = [{j:a for j,a in row.items() if a} for row in levels]
    assert compressed == levels
    assert all(sum(compressed[1-rho].values())+kernels[rho] == core[rho]
               for rho in (0,1))
    return compressed,core,kernels

def primary_torsion(multiplicities,ell):
    rows = []
    for row in multiplicities:
        primary = Counter()
        for j,a in row.items():
            for p,e in factor(ell*j):
                primary[p**e] += a
        rows.append(dict(sorted(primary.items())))
    return rows

def integer_json(obj):
    if isinstance(obj,dict):
        return {str(k):integer_json(v) for k,v in obj.items()}
    if isinstance(obj,(tuple,list)):
        return [integer_json(x) for x in obj]
    if isinstance(obj,(int,Integer)):
        return int(obj)
    return obj

out = {'engine':version(),'types':{},'boolean_blocks':{}}
for kind,n in [('A',i) for i in range(1,9)]+[('D',i) for i in range(4,9)]+[('E',i) for i in (6,7,8)]:
    positive,C,edges = native_roots(kind,n)
    b = euler_counts(positive,n,edges,(0,)*(n-1))
    assert b == expected_b(kind,n)
    for orientation in product((0,1),repeat=n-1):
        assert euler_counts(positive,n,edges,orientation) == b
    faces = face_counts(positive,n,edges)
    if kind == 'A':
        assert faces == [choose(n,k)*choose(n+k+2,k)//(k+1) for k in range(n+1)]
    if kind == 'D':
        assert faces == [choose(n,k)*choose(n+k-1,k)+choose(n-2,k-2)*choose(n+k-2,k)
                         for k in range(n+1)]
    h = 2**(n-1)*sum(faces)
    v = 2**(2*n-1)*faces[-1]
    kappa = [sum(b[d]*choose(2*(n-d),n-d-int(n%2 != nu)) for d in range(n+1))
             for nu in (0,1)]
    primitive = [sum(b[d]*(choose(2*(n-d),r-d)-choose(2*(n-d),r-d-2))
                     for d in range(n+1)) for r in range(n+1)]
    assert kappa == [sum(primitive[nu::2]) for nu in (0,1)]
    multiplicities,core,kernels = torsion_multiplicities(n,b)
    assert kernels == kappa
    if kind == 'E':
        assert faces == {6:[1,42,399,1547,2856,2499,833],
                         7:[1,70,945,5180,14105,20202,14560,4160],
                         8:[1,128,2408,17936,67488,140448,163856,100320,25080]}[n]
        assert [v-h,sum(kappa)] == {6:[1444320,34476],7:[30288448,304614],
                                    8:[755560320,3230830]}[n]
        assert kappa == {6:[18996,15480],7:[138810,165804],8:[1742040,1488790]}[n]
        expected_m = {
            6:[{1:18256,2:2824,3:48},{1:16542,2:1068,3:2}],
            7:[{1:161546,2:16016,3:154},{1:170597,2:32949,3:1163,4:1}],
            8:[{1:1897453,2:433058,3:24531,4:136},
               {1:1847846,2:248590,3:5490,4:2}]
        }
        assert multiplicities == expected_m[n]
        expected_primary = {
            6:{1:[{2:2824,3:48},{2:1068,3:2}],
               2:[{2:18304,3:48,4:2824},{2:16544,3:2,4:1068}]},
            7:{1:[{2:16016,3:154},{2:32949,3:1163,4:1}],
               2:[{2:161700,3:154,4:16016},
                  {2:171760,3:1163,4:32949,8:1}]},
            8:{1:[{2:433058,3:24531,4:136},{2:248590,3:5490,4:2}],
               2:[{2:1921984,3:24531,4:433058,8:136},
                  {2:1853336,3:5490,4:248590,8:2}]}
        }
        for ell in (1,2):
            assert primary_torsion(multiplicities,ell) == expected_primary[n][ell]
    row = {'b':b,'face_vector':faces,'orientation_count':2**(n-1),
           'positive_root_count':len(positive),'R_linear':[v-h,sum(kappa)],
           'primitive_ranks':primitive,'kappa':kappa,
           'core_parity_ranks':core,'torsion_multiplicities':multiplicities,
           'torsion_growth_exponents':[sum(a.values()) for a in multiplicities],
           'covers':{ell:{'free_rank':ell*(v-h)+sum(kappa),
                          'primary_torsion':primary_torsion(multiplicities,ell)}
                     for ell in (1,2,3,6)}}
    out['types'][kind+str(n)] = row
    print(kind,n,row,flush=True)
for q in range(9):
    for ell in (1,2,3,6):
        row = smith_block(q,ell)
        out['boolean_blocks'][str(q)+','+str(ell)] = row
        print('Smith',q,ell,row,flush=True)
with open('sage_verification_results.json','w') as stream:
    json.dump(integer_json(out),stream,indent=2)
    stream.write('\n')
