# KV reply registration and forwarding, statement check for #102

Compared `5cbbd7aa437` with `cd5a4470d73`. **All 288 matched linking statements hold by kernel conversion from the new theorems.** This includes client and connection premises as well as conclusions. The five registration axioms still require review. This is the author's check, following the request-logging walk suggested in [#102](https://github.com/mit-pdos/etcd-grove/issues/102#issuecomment-8006891331).

| Matched statements | Direct | Separate proof | Unrecovered |
|---|---:|---:|---:|
| Linking modules | 288 | 0 | 0 |
| Other modules | 484 | 44 | 5 |

The five leaves are `etcdTys_{compact,deleteRange,put,range,txn}`. Each asserts the **exact** reply model at one method name. The four ordinary replies now offer a choice in `recvOwn` between the client's ownership and a fancy update to the send predicate. Compaction instead strengthens `recv` to the send predicate. The walk finds exactly these five `pb*ResponseT_reg` axioms affected. It makes no claim that the old and new registrations can coexist.

In both builds only `client.etcd_kv_servedM_with`, `client.etcd_kv_served_withNR` and `grpcproxy.started` directly use the five lookups, each using all five. All three pass. A control run repeats those checks and checks the 39 named theorems in the affected `TopLevelRobustness` modules, plus the constructor and recursor types of `grpcproxy.Contracts`. Controls overlap the main counts.

## Scope and method

* From changed files follow reverse source imports within the project's `Spec` and `Proof` directories, including part roots. All 3,296 old and 3,299 new module sources matched the respective Git blobs. This bounds the walk to these revisions and excludes subsequent proxy work.
* Read private compiled module data. Follow declaration types and definition bodies on **both** sides. The separate use check also follows direct mentions in proof terms. Seed the five models and ten client specs explicitly, compare expression hashes, include added and removed definitions and pair the moved reply helpers from `grpcproxy` to `Forward`. Hashes select candidates. The kernel checks the actual terms. There were 24 new theorem names and no lost name after pairing.
* Count named `Perennial.EtcdGrove` theorems, excluding internal details. This includes some generated declarations. Check matches reached on either side, changed statement hashes and all moved helpers. Linking modules have final components beginning with `Link` or `Results`, or ending in `Linked`, `Results` or `TopLevelRobustness`.
* `OldNew` copies the old definitions needed by each old statement. It checks the new theorem directly at that type. For `grpcproxy.methods_regs`, `runs` and `started`, `Normalize` first checks in the old build that computing over the five concrete methods gives a definitionally equal type. This removes the embedded registration evidence before crossing builds.
* The 44 separate proofs recover five old receive views, use the five local satisfiability theorems, replay 33 interpretation witness proof terms over the copied definitions and prove one defining equation by reflexivity. A leaf records a statement the check did not recover.

## Replay

Use fully built worktrees at the two revisions with the pinned toolchain. From the new tree, set `packet` to the absolute directory containing this note, and `old` to the old worktree. The planner needs both Git objects. On a separate build host copy the scratch directory after planning.

```bash
d=.x/kv-proxy-walk
mkdir -p "$d"
for src in "$packet"/*.{lean,sh,py}.txt; do
    cp "$src" "$d/$(basename "$src" .txt)"
done
python3 -B "$d/plan.py"
bash "$d/check.sh" "$old"
diff -u "$packet/results.txt" "$d/results.txt"
diff -u "$packet/uses.txt" "$d/new-uses.txt"
```

The scratch directory also contains per-side paths, affected axioms, declaration pairings, unmatched names, imports and compiler logs. The script checks the source hashes and expects the compiled trees to be current.
