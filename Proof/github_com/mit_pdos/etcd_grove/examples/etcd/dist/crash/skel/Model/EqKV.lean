/- Lean-first (no Rocq counterpart).

**K1's parameters over a log-derived key-value state, with ≈ the equality (obligation rows B2-B6, kveq 2026-12-11).**
Phase 1 of the `kveq` work (`notes/crash-dev/kveq.md`) found
that an ≈ on backend images that ignores the meta bucket is not a congruence for apply: the compaction revision
(`scheduledCompactRev`/`finishedCompactRev`, meta keys) decides whether a `Range` at an old revision inside a write
`Txn` fails with `ErrCompacted` (`etcdserver/txn/range.go` `checkRange`, `mvcc/kvstore_txn.go:61`), so two images with
the same Key bucket and different compaction revisions apply the same entry to different Key buckets. The correction
taken here (PHASE1's option (A)): `KV` is the log-derived state the image certificate is written over, without the history a
compaction may drop (B1, `skel/KVImg.lean`: the fold's current key-value state and revision, the compaction revision
`crevOf`, the live lease ids, auth, the claim; not the mvcc history `kvModel`, which a backend's bytes do not
determine, so that `αd` stays a function of them), and **compaction freedom
(design §2 "Img" (a)) is in the realization of `KV` by a backend** (`mvccImage D L c u`: the Key bucket is `L`
compacted anywhere between the finished and the scheduled revision, `Spec/.../mvcc/EtcdBackend.lean`), not in ≈. Then
≈ is `Eq`, and:

- B2 (`kvEq` an equivalence): `Eq`'s;
- B3 (`kvEq_apply`, ≈ a congruence for apply, I-L/I-B): `congrArg`; the apply's content is K2's realization;
- B5 (`compactStep_eq`, E1): a compaction batch leaves the abstract state (`compactStep := Eq`); it moves the backend
  and `mvccImage`'s `u`, which K2's compaction law covers;
- B6 (`createMeta_eq`, E2): `CreateMetaBucket` writes the meta bucket only, outside `KV` (`createMeta := id`);
- B4 (`sessions_zero`, I-L): exactly the model's fact that an entry taking no session writes nothing (`hsess`);
- `preKV_eq` (I-F): the pre-`Create` data is the empty state (`preKV := (· = kv0)`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.Base

@[expose] public section

set_option autoImplicit false

namespace Perennial.EtcdGrove.Skel.Model

/-- **K1's parameters with ≈ the equality** (I-B's image equivalence, design §2 "Img" (a), with compaction freedom moved
into the realization: see the module docstring). The arguments are B1's model: entries, the log-derived key-value state
and its initial value, the apply (`server.go:1935-1991` → `apply.Apply`), ConfStates and `confAt` (I-M), the WAL's
metadata, the session count (I-L, `batch_tx.go:111-121`); `hsess` is B4's content: an entry taking no batch-lock session
(`server.go:1985-1991, 2054-2057`: CI moved outside the lock) leaves the state as it was. -/
def Params.ofEq (Ent KV Conf Md : Type) (kv0 : KV) (applyE : KV → Ent → KV) (confAt : List Ent → Conf)
    (sessions : Ent → Nat) (hsess : ∀ kv e, sessions e = 0 → applyE kv e = kv) : Params where
  Ent := Ent
  KV := KV
  Conf := Conf
  Md := Md
  kv0 := kv0
  applyE := applyE
  kvEq := Eq
  kvEq_refl := fun _ => rfl
  kvEq_symm := fun _ _ h => h.symm
  kvEq_trans := fun _ _ _ h1 h2 => h1.trans h2
  kvEq_apply := fun _ _ e h => congrArg (applyE · e) h
  confAt := confAt
  sessions := sessions
  sessions_zero := hsess
  compactStep := Eq
  compactStep_eq := fun _ _ h => h.symm
  createMeta := id
  createMeta_eq := fun _ => rfl
  preKV := (· = kv0)
  preKV_eq := fun _ h => h

/-- **K1's parameters with ≈ the equality of a projection** (B8, kveq 2026-12-11): `KV` carries, beside the
log-derived state `π kv` that the apply reads and changes, facts of the backend no entry reads (I-F's pre-`Create`
class, D3-13: `bkPreImageU`, which K1's I-F must carry to `bootstrapBackend`'s spec), and ≈ compares the projections.
`Params.ofEq` is the case `π = id`. The laws: the apply's projection depends only on the projection (`hcongr`, B3's
content at the parameter level), a no-session entry keeps it (`hsess`, B4), and pre-`Create` data projects to the
initial state (`hpre`). -/
def Params.ofProj (Ent KV K Conf Md : Type) (π : KV → K) (kv0 : KV) (applyE : KV → Ent → KV)
    (hcongr : ∀ a b e, π a = π b → π (applyE a e) = π (applyE b e)) (confAt : List Ent → Conf)
    (sessions : Ent → Nat) (hsess : ∀ kv e, sessions e = 0 → π (applyE kv e) = π kv)
    (preKV : KV → Prop) (hpre : ∀ a, preKV a → π a = π kv0) : Params where
  Ent := Ent
  KV := KV
  Conf := Conf
  Md := Md
  kv0 := kv0
  applyE := applyE
  kvEq := fun a b => π a = π b
  kvEq_refl := fun _ => rfl
  kvEq_symm := fun _ _ h => h.symm
  kvEq_trans := fun _ _ _ h1 h2 => h1.trans h2
  kvEq_apply := hcongr
  confAt := confAt
  sessions := sessions
  sessions_zero := hsess
  compactStep := fun a b => π a = π b
  compactStep_eq := fun _ _ h => h.symm
  createMeta := id
  createMeta_eq := fun _ => rfl
  preKV := preKV
  preKV_eq := hpre

section lemmas
variable {Ent KV Conf Md : Type} {kv0 : KV} {applyE : KV → Ent → KV} {confAt : List Ent → Conf}
  {sessions : Ent → Nat} {hsess : ∀ kv e, sessions e = 0 → applyE kv e = kv}

/-- With ≈ the equality, `Img`'s key-value part pins the backend's state: it is the image of the log up to its
consistent index (I-B). -/
theorem Params.ofEq_Img_kv {C : List Ent} {D : Data (Params.ofEq Ent KV Conf Md kv0 applyE confAt sessions hsess)}
    (h : Img _ C D) : D.kv = img _ (C.take D.ci) := h.2.1

/-- A boot stage's key-value state is the initial one (design §2 "Img" (c), I-F). -/
theorem Params.ofEq_bootStage_kv {D : Data (Params.ofEq Ent KV Conf Md kv0 applyE confAt sessions hsess)}
    (h : bootStage _ D) : D.kv = kv0 := h.2

end lemmas

end Perennial.EtcdGrove.Skel.Model
