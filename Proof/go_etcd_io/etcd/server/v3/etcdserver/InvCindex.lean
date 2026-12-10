/-
etcd's consistent index (`server/v3/etcdserver/cindex/cindex.go`) and its reads and writes of
the backend (`server/v3/storage/schema/cindex.go`): the shared vocabulary of
`Spec/consistentIndex__*.lean`, `Spec/NewConsistentIndex.lean` and the `schema` specs.
Lean-first (no Rocq counterpart).

A `consistentIndex` caches the backend's `consistent_index` key: the index of the last raft
entry whose effects the backend holds. Its four `uint64`s are atomics; `be` is the backend
it lazily loads the index from, under `mutex`.

**The index and its term.** `consistentIndex`/`term` are read and written by several
goroutines (the apply thread sets them; a backend commit, under the batch transaction's lock,
saves them with `UnsafeSave`), so they live in an invariant (`ciInv`) with half of a ghost
variable mirroring the index; the client holds the other half (`ciIdx γ k`), which it
keeps in its own invariant. The specs of the operations that read or write the index are
logically atomic, in Perennial's style for `sync/atomic`: the caller passes a fancy update
that, at the moment the index is read or stored, hands over `ciIdx γ k` and gets it back
(updated). The term is not mirrored: only the backend's copy of it is ever read back.
(keepfix-d, 2026-11-27: until then `SetConsistentIndex` stored the index, *then* the term, in two
atomic steps, so a concurrent `UnsafeSave` could save a new index with the old term,
`nonissues/etcd-cindex-torn-index-term.md`, and the specs said nothing about the term.) The fork
makes the pair one: `SetConsistentIndex` and `UnsafeSave` both hold `pairMu`, and the index is
stored only under it. The pair's invariant (`ciPairInv`, the mutex's) holds the term and a second
mirror of the index (`γ.pk`, its other half in `ciInv`), so that the holder of `pairMu` knows the
index, and keeps the client's **pair predicate** `P k t` (persistent, a parameter of `isCI`) for a
non-zero index `k`: the server's is `srvCIPair` ("`t` is the term of the committed entry `k`", the
boot step's snapshot label). `UnsafeSave` gives the predicate of the pair it saves.

**The applying index** (`applyingIndex`/`applyingTerm`) is only ever accessed by the apply
thread, which owns the two fields outright (`ciApplying`).

**The backend field.** `be` is written by `SetBackend` under `mutex`, read by
`ConsistentIndex` under `mutex`, and read by `UnsafeConsistentIndex` *without* it. So half
of `ci.be ↦ b` is the mutex's, the other half the owner's (`ciOwner ci b`, the apply
thread's): writing needs both, reading either. Every caller of `ConsistentIndex` in etcd is
on the apply path (the apply loop, the entry applier's deferred update, the auth applier,
`snapshot`), so its spec asks for `ciOwner` too.

**The backend's meta keys** are an abstract view `View : MetaCI → IProp`, chosen by the
client: `metaReader r E View` is the contract of an `UnsafeReader` whose `UnsafeRange` on the
two keys is a linearizable read of the view (a fancy update at mask `E`), `metaReadTx` that
of a `ReadTx` (`RLock`/`RUnlock` too), `isMetaBackend b E View RT BL` that of a `Backend` whose
`ReadTx()` returns one; (2026-11-29, the meta-read fix) every read holds a token: a `ReadTx`'s
locked reads the one its `RLock` gives for the reader's token `RT` (back at `RUnlock`), its unlocked
reads (`UnsafeConsistentIndex`'s, made under the backend's batch lock) `BL`, the lock holder's; `metaWriter tx TM` is the contract of the batch transaction (an
`UnsafeReadWriter`) the lock holder writes through, whose meta keys are `TM m`, owned. These
are definitions: a client supplies the triples with its backend, as raft's clients do with
`Storage`. A stored value is the 8-byte big-endian encoding of a non-zero `uint64`; an absent
key reads as 0 (`schema` never stores 0).

**Slices read under a resource** (2026-10-13, unit 7): a read's value slice is readable with
`Acc m` (`metaValsA`): the real batch transaction's slices are bbolt's, valid while its lock is
held (`Acc := TM`, the lock holder's meta keys: `metaWriter`); a `ReadTx`'s are the assumed
contract's, `Acc := True`. **Puts with tokens**: `metaWriter tx TM PTi PTt`'s puts of the index and
of the term each spend a token (`PTi`, `PTt`): the real backend's pre-commit hook may put at most
`hookMax` entries, so the hook's batch transaction hands out one token per key
(`CindexBackend.lean`); the puts store non-zero values only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.etcd.server.v3.storage

/-! ## Big-endian encoding -/

/-- The big-endian encoding of `x` (`binary.BigEndian.PutUint64`). -/
def u64Be (x : w64) : List w8 := (u64Le x).reverse

/-- Big-endian decoding of 8 bytes (`binary.BigEndian.Uint64`). -/
def beToU64 (bs : List w8) : w64 := leToU64 bs.reverse

theorem beToU64_u64Be (x : w64) : beToU64 (u64Be x) = x := by
  simp [beToU64, u64Be, u64Le_to_word]

theorem u64Be_length (x : w64) : (u64Be x).length = 8 := by
  simp [u64Be, u64Le_length]

/-! ## The meta keys -/

/-- The backend's `consistent_index` and `term` keys, as `uint64`s (0: absent). -/
abbrev MetaCI := w64 × w64

/-- The meta keys after `UnsafeUpdateConsistentIndex(tx, k, t)` on `m`: nothing if `k = 0`,
else the index `k`, and the term `t` if it is not 0. -/
def metaAfterSave (m : MetaCI) (k t : w64) : MetaCI :=
  if k = W64 0 then m else (k, if t = W64 0 then m.2 else t)

-- The field addresses of a `consistentIndex`.
section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

abbrev ciIdxAddr (ci : Loc) : Loc := structFieldRef consistentIndex go!"consistentIndex" ci
abbrev ciTermAddr (ci : Loc) : Loc := structFieldRef consistentIndex go!"term" ci
abbrev ciAppIdxAddr (ci : Loc) : Loc := structFieldRef consistentIndex go!"applyingIndex" ci
abbrev ciAppTermAddr (ci : Loc) : Loc := structFieldRef consistentIndex go!"applyingTerm" ci
abbrev ciBeAddr (ci : Loc) : Loc := structFieldRef consistentIndex go!"be" ci
abbrev ciMutexAddr (ci : Loc) : Loc := structFieldRef consistentIndex go!"mutex" ci
abbrev ciPairMuAddr (ci : Loc) : Loc := structFieldRef consistentIndex go!"pairMu" ci
abbrev ciRaftTermAddr (ci : Loc) : Loc := structFieldRef consistentIndex go!"raftTerm" ci

end addrs

/-- (keepfix (c)) The raft term after `SetRaftTerm(r)` on `rt`: the larger (`if r > rt { rt = r }`). -/
def rtMax (rt r : w64) : w64 := if uint.Z rt < uint.Z r then r else rt

/-- Raising the raft term from `0` gives the new term. (Moved from `BootRestartWal`, 2026-12-10.) -/
theorem rtMax_zero_left (t : w64) : rtMax (W64 0) t = t := by
  unfold rtMax
  split
  · rfl
  · rename_i h; word

/-- The consistent index's invariant's namespace. -/
abbrev ciN : Namespace := nroot.@"cindex"

/-- The ghost names of a consistent index. -/
structure CINames where
  /-- `ghostVar w64`: the index (half in `ciInv`, half the client's `ciIdx`) -/
  idx : GName
  /-- (keepfix-d) `ghostVar w64`: the index again (half in `ciInv`, half in `ciPairInv`) -/
  pk : GName
  /-- (keepfix (c)) `ghostVar w64`: the raft term (half in `ciPairInv`, half the apply thread's `ciRaftTerm`) -/
  rt : GName

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The client's view of the index: it is `k`. -/
def ciIdx (γ : CINames) (k : w64) : IProp GF := ghostVar γ.idx (1 : Qp).half k

instance ciIdx_timeless (γ : CINames) (k : w64) : Timeless (ciIdx (GF := GF) γ k) := by
  unfold ciIdx; infer_instance

/-- (keepfix (c)) The apply thread's view of the raft term field. -/
def ciRaftTerm (γ : CINames) (rt : w64) : IProp GF := ghostVar γ.rt (1 : Qp).half rt

instance ciRaftTerm_timeless (γ : CINames) (rt : w64) : Timeless (ciRaftTerm (GF := GF) γ rt) := by
  unfold ciRaftTerm; infer_instance

/-- The client's view agrees with the invariant's half. -/
theorem ciIdx_agree (γ : CINames) (k k0 : w64) :
    ciIdx (GF := GF) γ k ⊢ ghostVar γ.idx (1 : Qp).half k0 -∗ ⌜k = k0⌝ := by
  unfold ciIdx
  iintro H1 H2
  icombine H1 H2 gives %Heq
  ipureintro; exact Heq.2

/-- The index field, with the invariant's halves of the index's two mirrors. (keepfix-d: the term
field moved to `ciPairInv`.) -/
def ciInv (ci : Loc) (γ : CINames) : IProp GF :=
  iprop(∃ k : w64, ciIdxAddr ci ↦ k ∗ ghostVar γ.idx (1 : Qp).half k ∗ ghostVar γ.pk (1 : Qp).half k)

/-- (keepfix-d) **The pair mutex's invariant**: the term field, the other half of the index's
second mirror, and the client's pair predicate `P` of the stored pair when its index is not 0.
(keepfix (c)) Also the raft term field with its mirror's other half; the predicate is of the triple. -/
def ciPairInv (ci : Loc) (γ : CINames) (P : w64 → w64 → w64 → IProp GF) : IProp GF :=
  iprop(∃ k t rt : w64, ghostVar γ.pk (1 : Qp).half k ∗ ciTermAddr ci ↦ t ∗
    ciRaftTermAddr ci ↦ rt ∗ ghostVar γ.rt (1 : Qp).half rt ∗ (⌜k = W64 0⌝ ∨ □ P k t rt))

/-- The mutex's half of the backend field. -/
def ciLockInv (ci : Loc) : IProp GF :=
  iprop(∃ b : GoInterface, typedPointsto (ciBeAddr ci) b (DFrac.own (1 : Qp).half))

/-- `ci` is a consistent index with ghost names `γ` (persistent). -/
def isCI (ci : Loc) (γ : CINames) (P : w64 → w64 → w64 → IProp GF) : IProp GF :=
  iprop(inv ciN (ciInv ci γ) ∗ sync.isMutex (ciMutexAddr ci) (ciLockInv ci) ∗
    sync.isMutex (ciPairMuAddr ci) (ciPairInv ci γ P))

instance isCI_persistent (ci : Loc) (γ : CINames) (P : w64 → w64 → w64 → IProp GF) :
    Persistent (isCI (GF := GF) ci γ P) := by
  unfold isCI; infer_instance

/-- The owner's half of the backend field: the backend is `b`. -/
def ciOwner (ci : Loc) (b : GoInterface) : IProp GF :=
  typedPointsto (ciBeAddr ci) b (DFrac.own (1 : Qp).half)

/-- The two halves of the backend field make the whole. -/
theorem ciBe_halves (ci : Loc) (b : GoInterface) :
    typedPointsto (GF := GF) (ciBeAddr ci) b (DFrac.own (1 : Qp).half) ∗
      typedPointsto (ciBeAddr ci) b (DFrac.own (1 : Qp).half) ⊣⊢
    typedPointsto (ciBeAddr ci) b (DFrac.own 1) := by
  have h := (typedPointsto_dfractional (GF := GF) (ciBeAddr ci) b).dfractional
    (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)
  rw [DFrac.op_own, Qp.half_add_half] at h
  exact h.symm

/-- The applying index and term, owned by the apply thread. -/
def ciApplying (ci : Loc) (a t : w64) : IProp GF :=
  iprop(ciAppIdxAddr ci ↦ a ∗ ciAppTermAddr ci ↦ t)

/-! ## The backend's contracts -/

/-- `vs` is what `UnsafeRange` returns for a meta key holding `x` (0: absent): no value, or
the one value, the encoding of `x`, readable while `Acc` is held (a fraction of it, given back
with `Acc`). -/
def metaValsA (Acc : IProp GF) (vs : GoSlice) (x : w64) : IProp GF :=
  if x = W64 0 then iprop(vs ↦*□ ([] : List GoSlice))
  else iprop(∃ s : GoSlice, vs ↦*□ [s] ∗
    □ (Acc -∗ ∃ dq : DFrac, s ↦*{dq} u64Be x ∗ (s ↦*{dq} u64Be x -∗ Acc)))

instance metaValsA_persistent (Acc : IProp GF) (vs : GoSlice) (x : w64) :
    Persistent (metaValsA Acc vs x) := by
  unfold metaValsA; split <;> infer_instance

/-- A linearizable read of the view `View` at mask `E`, continuing with `Ψ` of what it read. -/
def readAU (E : CoPset) (View : MetaCI → IProp GF) (Ψ : MetaCI → IProp GF) : IProp GF :=
  iprop(|={⊤,E}=> ∃ m : MetaCI, View m ∗ (View m ={E,⊤}=∗ Ψ m))

/-- `UnsafeRange` of the reader `r` on a meta key (bucket `Meta`, the key's name, no end key,
no limit), holding the reader's token `Tok` (lent, given back with the result), reads `sel m` of
the view, its value readable with `Acc m` and `Tok` (2026-11-29, the meta-read fix: until then no
token, so that a `ReadTx`'s reads were callable without its `RLock` or the batch lock, which the
real `readTx` cannot meet: its read buffer is written by the batch lock holder's write-back). -/
def metaRangeSpec (r : GoInterfaceOk) (keyName : GoString) (sel : MetaCI → w64) (E : CoPset)
    (View : MetaCI → IProp GF) (Acc : MetaCI → IProp GF) (Tok : IProp GF) : IProp GF :=
  iprop(∀ (b : GoInterface) (key : GoSlice) (Φ : val → IProp GF),
    globalAddr schema.Meta ↦□ b -∗ key ↦*□ keyName -∗ Tok -∗
    readAU E View (fun m => iprop(∀ (ks vs : GoSlice),
      metaValsA iprop(Acc m ∗ Tok) vs (sel m) ∗ Tok -∗ Φ (PairV #ks #vs))) -∗
    WP (App (App (App (App (Val #(methods r.ty go!"UnsafeRange" r.v)) (Val #b)) (Val #key))
          (Val #(slice.nil))) (Val #(W64 0))) {{ Φ }})

/-- `r` is an `UnsafeReader` whose meta keys are a linearizable view `View`, read holding the
token `Tok`, its values readable with `Acc` and `Tok` (persistent). -/
def metaReader (r : GoInterfaceOk) (E : CoPset) (View : MetaCI → IProp GF)
    (Acc : MetaCI → IProp GF) (Tok : IProp GF) : IProp GF :=
  iprop(□ metaRangeSpec r schema.ciKeyBytes Prod.fst E View Acc Tok ∗
    □ metaRangeSpec r schema.termKeyBytes Prod.snd E View Acc Tok)

instance metaReader_persistent (r : GoInterfaceOk) (E : CoPset) (View : MetaCI → IProp GF)
    (Acc : MetaCI → IProp GF) (Tok : IProp GF) : Persistent (metaReader r E View Acc Tok) := by
  unfold metaReader; infer_instance

/-- (M5 bootfix, 2026-12-10, coordinator-E #84 7590592943) `vs` is what `UnsafeRange` returns for the raft-term
key (`consistentIndexRaftTerm`, `schema/cindex.go:64-70`) when `schema.UnsafeReadConsistentIndexRaftTerm` reads `r`
of it (`metaRaftTermOf`, `CindexBackend.lean`): for `some (i, t)` one value, the 16 bytes `u64Be i ++ u64Be t`;
for `none` no value, or one whose length is not 16; each readable while `Tok` is held (a fraction of it, given
back with `Tok`). -/
def metaValsR (Tok : IProp GF) (vs : GoSlice) (r : Option (w64 × w64)) : IProp GF :=
  match r with
  | some (i, t) => iprop(∃ s : GoSlice, vs ↦*□ [s] ∗
      □ (Tok -∗ ∃ dq : DFrac, s ↦*{dq} (u64Be i ++ u64Be t) ∗ (s ↦*{dq} (u64Be i ++ u64Be t) -∗ Tok)))
  | none => iprop(vs ↦*□ ([] : List GoSlice) ∨ ∃ s : GoSlice, vs ↦*□ [s] ∗
      □ (Tok -∗ ∃ (dq : DFrac) (bs : List w8), ⌜bs.length ≠ 16⌝ ∗ s ↦*{dq} bs ∗ (s ↦*{dq} bs -∗ Tok)))

instance metaValsR_persistent (Tok : IProp GF) (vs : GoSlice) (r : Option (w64 × w64)) :
    Persistent (metaValsR Tok vs r) := by
  unfold metaValsR; split <;> infer_instance

/-- (M5 bootfix, 2026-12-10, coordinator-E #84 7590592943; corrected #84 7592192215/7592216389) **The read of the
raft-term key**: `UnsafeRange` of the reader `r` on the `Meta` bucket's `consistentIndexRaftTerm` key (no end key, no
limit), holding the token `Tok` (lent, given back with the result), returns `metaValsR Tok vs x` of some value `x`
it read, of which `ViewR x` holds: the callee chooses `x`, and `ViewR` is a fact the producer guarantees of what it
really read (default: none). (Until 7592216389 a caller-supplied read AU `|={⊤,E}=> ∃ x, ViewR x ∗ …`: with a view
that does not pin one value under ghost authority, as `fun _ => True`, the caller chose `x`, and could "prove" the read
returns any value: false of Go.) -/
def metaRangeSpecR (r : GoInterfaceOk) (ViewR : Option (w64 × w64) → IProp GF)
    (Tok : IProp GF) : IProp GF :=
  iprop(∀ (b : GoInterface) (key : GoSlice) (Φ : val → IProp GF),
    globalAddr schema.Meta ↦□ b -∗ key ↦*□ schema.raftTermKeyBytes -∗ Tok -∗
    (∀ (x : Option (w64 × w64)) (ks vs : GoSlice), ViewR x -∗ metaValsR Tok vs x ∗ Tok -∗ Φ (PairV #ks #vs)) -∗
    WP (App (App (App (App (Val #(methods r.ty go!"UnsafeRange" r.v)) (Val #b)) (Val #key))
          (Val #(slice.nil))) (Val #(W64 0))) {{ Φ }})

/-- A read of the raft-term key whose value is lent by `Tok` is one by `Tok ∗ G` (`G` kept). -/
theorem metaValsR_frame (Tok G : IProp GF) (vs : GoSlice) (x : Option (w64 × w64)) :
    metaValsR Tok vs x ⊢ metaValsR iprop(Tok ∗ G) vs x := by
  unfold metaValsR
  rcases x with _ | ⟨i, t⟩
  · iintro (#Hv | ⟨%s, #Hv, #Hacc⟩)
    · ileft; iexact Hv
    · iright; iexists s; iframe Hv
      iintro !> ⟨HT, HG⟩
      icases Hacc $$ HT with ⟨%dq, %bs, %hl, Hs, Hb⟩
      iexists dq, bs
      iframe Hs
      isplitr
      · ipureintro; exact hl
      iintro Hs
      iframe HG
      iapply Hb $$ Hs
  · iintro ⟨%s, #Hv, #Hacc⟩
    iexists s; iframe Hv
    iintro !> ⟨HT, HG⟩
    icases Hacc $$ HT with ⟨%dq, Hs, Hb⟩
    iexists dq
    iframe Hs
    iintro Hs
    iframe HG
    iapply Hb $$ Hs

/-- `metaRangeSpecR` with `G` added to the token (kept with it). -/
theorem metaRangeSpecR_frame (r : GoInterfaceOk) (ViewR : Option (w64 × w64) → IProp GF)
    (Tok G : IProp GF) :
    metaRangeSpecR r ViewR Tok ⊢ metaRangeSpecR r ViewR iprop(Tok ∗ G) := by
  iintro Hr
  unfold metaRangeSpecR
  iintro %b %key %Φ #HM #Hk ⟨HT, HG⟩ HΦ
  iapply Hr $$ %b %key %Φ HM Hk HT
  iintro %x %ks %vs HV ⟨#Hv, HT⟩
  iapply HΦ $$ %x %ks %vs HV
  isplitr [HT HG]
  · iapply metaValsR_frame $$ Hv
  · iframe HT HG

/-- (b1-schema, 2026-12-04) `vs` is what `UnsafeRange` returns for the `storageVersion` key (limit 1): some
values, the first (if any) readable while `Tok` is held (a fraction of it, given back with `Tok`), any bytes
(the key is no hook's: what it holds is not constrained). -/
def svValsA (Tok : IProp GF) (vs : GoSlice) : IProp GF :=
  iprop(∃ ss : List GoSlice, vs ↦*□ ss ∗ (⌜ss = []⌝ ∨ ∃ (s : GoSlice) (rest : List GoSlice), ⌜ss = s :: rest⌝ ∗
    □ (Tok -∗ ∃ (dq : DFrac) (bs : List w8), s ↦*{dq} bs ∗ (s ↦*{dq} bs -∗ Tok))))

instance svValsA_persistent (Tok : IProp GF) (vs : GoSlice) : Persistent (svValsA Tok vs) := by
  unfold svValsA; infer_instance

/-- (b1-schema, 2026-12-04) **The raw read of the storage version**: `UnsafeRange` of the reader `r` on the
`Meta` bucket's `storageVersion` key (no end key, limit 1), holding the token `Tok` (lent, given back with the
result), returns values `svValsA`: `version.go`'s `UnsafeReadStorageVersion`, under the same `RLock` as the
consistent-index reads (`metaReadTx`). -/
def svRangeSpec (r : GoInterfaceOk) (Tok : IProp GF) : IProp GF :=
  iprop(∀ (b : GoInterface) (key : GoSlice) (Φ : val → IProp GF),
    globalAddr schema.Meta ↦□ b -∗ key ↦*□ schema.svKeyBytes -∗ Tok -∗
    (∀ (ks vs : GoSlice), svValsA Tok vs ∗ Tok -∗ Φ (PairV #ks #vs)) -∗
    WP (App (App (App (App (Val #(methods r.ty go!"UnsafeRange" r.v)) (Val #b)) (Val #key))
          (Val #(slice.nil))) (Val #(W64 1))) {{ Φ }})

/-- `svRangeSpec` with `G` added to the token (kept with it). -/
theorem svRangeSpec_frame (r : GoInterfaceOk) (Tok G : IProp GF) :
    svRangeSpec r Tok ⊢ svRangeSpec r iprop(Tok ∗ G) := by
  iintro Hr
  iunfold svRangeSpec at Hr
  iunfold svRangeSpec
  iintro %b %key %Φ #HM #Hk ⟨HT, HG⟩ HΦ
  iapply Hr $$ %b %key %Φ HM Hk HT
  iintro %ks %vs ⟨#Hv, HT⟩
  iapply HΦ $$ %ks %vs
  isplitr [HT HG]
  · iunfold svValsA at Hv
    iunfold svValsA
    icases Hv with ⟨%ss, #Hss, (%h | ⟨%s, %rest, %h, #Hacc⟩)⟩
    · iexists ss; iframe Hss; ileft; ipureintro; exact h
    · iexists ss; iframe Hss; iright; iexists s, rest
      isplitr
      · ipureintro; exact h
      iintro !> ⟨HT, HG⟩
      icases Hacc $$ HT with ⟨%dq, %bs, Hs, Hb⟩
      iexists dq, bs
      iframe Hs
      iintro Hs
      iframe HG
      iapply Hb $$ Hs
  · iframe HT HG

/-- (b1-schema, 2026-12-04) **The view's persistent opener**: the view `View` can always be opened at mask
`E` and closed again (a pure view's, `pureMeta`: `BootMetaView.lean`'s `pureMeta_open_*`), so that a read whose
continuation does not depend on what it reads (`schema.Validate`'s: only `term == 0` is tested, and either
way it returns) needs no atomic update of the caller's. -/
def metaViewOpen (E : CoPset) (View : MetaCI → IProp GF) : IProp GF :=
  iprop(□ (|={⊤,E}=> ∃ m : MetaCI, View m ∗ (View m ={E,⊤}=∗ True)))

instance metaViewOpen_persistent (E : CoPset) (View : MetaCI → IProp GF) :
    Persistent (metaViewOpen E View) := by
  unfold metaViewOpen; infer_instance

/-- `rt` is a `ReadTx` whose meta keys are the view `View`, for the reader's budget token `RT`
(as mvcc's `metaReadTx`, `InvStore.lean`): `RLock` takes `RT` and gives a token `Tok` of the locked
read, under which its reads are `metaReader`'s (the values readable while `Tok` is held), and
`RUnlock` takes `Tok` back for `RT`. (2026-11-29, the meta-read fix: until then `RLock` and
`RUnlock` at `True` and the reads at no token, false of the real `readTx`: an `RUnlock` without
`RLock` is Go's fatal `sync: RUnlock of unlocked RWMutex`, and an unlocked read races the
write-back.) (b1-schema, 2026-12-04, coordinator-E #50 7399376491) Under the same token, the raw read of
the `storageVersion` key (`svRangeSpec`), for `schema.Validate`'s `UnsafeDetectSchemaVersion`. (M5 bootfix, 2026-12-10, coordinator-E #84 7590592943) And the
read of the raft-term key, of which `ViewR` holds (`metaRangeSpecR`, the callee's choice; default: no fact), for
`schema.ReadConsistentIndexRaftTerm` (`catchUpWithBackend`, `bootstrap.go:768`). -/
def metaReadTx (rt : GoInterfaceOk) (E : CoPset) (View : MetaCI → IProp GF) (RT : IProp GF)
    (ViewR : Option (w64 × w64) → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(□ ({{ RT }} (App (Val #(methods rt.ty go!"RLock" rt.v)) (Val #()))
    {{ RET #(); ∃ Tok : IProp GF, Tok ∗ metaReader rt E View (fun _ => iprop(True)) Tok ∗
        □ svRangeSpec rt Tok ∗ □ metaRangeSpecR rt ViewR Tok ∗
        □ ({{ Tok }} (App (Val #(methods rt.ty go!"RUnlock" rt.v)) (Val #())) {{ RET #(); RT }}) }}))

instance metaReadTx_persistent (rt : GoInterfaceOk) (E : CoPset) (View : MetaCI → IProp GF)
    (RT : IProp GF) (ViewR : Option (w64 × w64) → IProp GF) : Persistent (metaReadTx rt E View RT ViewR) := by
  unfold metaReadTx; infer_instance

/-- `b` is a `Backend` whose `ReadTx()` returns a `metaReadTx` of the view `View` for the reader's
token `RT`, whose reads without `RLock` (`schema.UnsafeReadConsistentIndex(be.ReadTx())`, by the
holder of the backend's batch lock: `UnsafeConsistentIndex`) hold `BL`, the batch lock holder's
resource (2026-11-29, the meta-read fix: until then none). -/
def isMetaBackend (b : GoInterface) (E : CoPset) (View : MetaCI → IProp GF) (RT BL : IProp GF)
    (ViewR : Option (w64 × w64) → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(∃ bi : GoInterfaceOk, ⌜b = GoInterface.ok bi⌝ ∗
    □ ({{ True }} (App (Val #(methods bi.ty go!"ReadTx" bi.v)) (Val #()))
       {{ (rt : GoInterfaceOk), RET #(GoInterface.ok rt);
          metaReadTx rt E View RT ViewR ∗ metaReader rt E View (fun _ => iprop(True)) BL }}))

instance isMetaBackend_persistent (b : GoInterface) (E : CoPset) (View : MetaCI → IProp GF)
    (RT BL : IProp GF) (ViewR : Option (w64 × w64) → IProp GF) :
    Persistent (isMetaBackend b E View RT BL ViewR) := by
  unfold isMetaBackend; infer_instance

/-- (M5 bootfix, 2026-12-10, #84 7592216389) **The raft-term read's fact weakened**: the callee chooses the value
read, so a read of which `ViewR` holds is one of which any consequence `ViewR'` holds. -/
theorem metaRangeSpecR_mono (r : GoInterfaceOk) (ViewR ViewR' : Option (w64 × w64) → IProp GF) (Tok : IProp GF) :
    □ (∀ x, ViewR x -∗ ViewR' x) ⊢ metaRangeSpecR r ViewR Tok -∗ metaRangeSpecR r ViewR' Tok := by
  iintro #Hw Hr
  unfold metaRangeSpecR
  iintro %b %key %Φ #HM #Hk HT HΦ
  iapply Hr $$ %b %key %Φ HM Hk HT
  iintro %x %ks %vs HV Hv
  iapply HΦ $$ %x %ks %vs [HV] Hv
  iapply Hw $$ HV

/-- `metaReadTx` with the raft-term read's fact weakened (`metaRangeSpecR_mono`). -/
theorem metaReadTx_monoR (rt : GoInterfaceOk) (E : CoPset) (View : MetaCI → IProp GF) (RT : IProp GF)
    (ViewR ViewR' : Option (w64 × w64) → IProp GF) :
    □ (∀ x, ViewR x -∗ ViewR' x) ⊢ metaReadTx rt E View RT ViewR -∗ metaReadTx rt E View RT ViewR' := by
  iintro #Hw #Htx
  unfold metaReadTx
  iintro !> %Φ !> HRT HΦ
  wp_apply Htx $$ [$HRT] as ⟨%Tok, HTok, #Hrd, #Hsv, #HrR, #HRU⟩
  iapply HΦ
  iexists Tok
  iframe HTok Hrd Hsv HRU
  iintro !>
  iapply metaRangeSpecR_mono $$ Hw HrR

/-- `isMetaBackend` with the raft-term read's fact weakened (`metaRangeSpecR_mono`). -/
theorem isMetaBackend_monoR (b : GoInterface) (E : CoPset) (View : MetaCI → IProp GF) (RT BL : IProp GF)
    (ViewR ViewR' : Option (w64 × w64) → IProp GF) :
    □ (∀ x, ViewR x -∗ ViewR' x) ⊢ isMetaBackend b E View RT BL ViewR -∗ isMetaBackend b E View RT BL ViewR' := by
  iintro #Hw Hm
  unfold isMetaBackend
  icases Hm with ⟨%bi, %Hb, #HR⟩
  iexists bi
  isplitr
  · ipureintro; exact Hb
  iintro !> %Φ !> - HΦ
  wp_apply HR as %rt ⟨#Htx, #Hrd⟩
  iapply HΦ
  iframe Hrd
  iapply metaReadTx_monoR $$ Hw Htx

/-- `isMetaBackend` forgetting the raft-term read's fact (the default, no fact). -/
theorem isMetaBackend_forgetR (b : GoInterface) (E : CoPset) (View : MetaCI → IProp GF) (RT BL : IProp GF)
    (ViewR : Option (w64 × w64) → IProp GF) :
    isMetaBackend b E View RT BL ViewR ⊢ isMetaBackend b E View RT BL := by
  iintro Hm
  iapply isMetaBackend_monoR b E View RT BL ViewR (fun _ => iprop(True)) $$ [] Hm
  iintro !> %_ _
  itrivial

/-- `UnsafePut` of the batch transaction `tx` on a meta key: the key's stored value becomes the
encoding of `x` (`upd m x`), not 0; the transaction keeps the value slice; a put token `PT`. -/
def metaPutSpec (tx : GoInterfaceOk) (keyName : GoString) (upd : MetaCI → w64 → MetaCI)
    (TM : MetaCI → IProp GF) (PT : IProp GF) : IProp GF :=
  iprop(∀ (b : GoInterface) (key val : GoSlice) (m : MetaCI) (x : w64),
    {{ globalAddr schema.Meta ↦□ b ∗ key ↦*□ keyName ∗ val ↦* u64Be x ∗ TM m ∗ PT ∗
        ⌜x ≠ W64 0⌝ }}
      (App (App (App (Val #(methods tx.ty go!"UnsafePut" tx.v)) (Val #b)) (Val #key)) (Val #val))
    {{ RET #(); TM (upd m x) }})

/-- `tx` is a batch transaction (`UnsafeReadWriter`) whose meta keys are `TM m`, owned by the
holder of its lock: it reads them (`metaReader` at mask `⊤`, at no token: the reads take `TM`,
which only the lock holder owns, so no other thread reads or writes the transaction's buffer then;
the values readable while `TM m` is held) and writes them (the index's put spends `PTi`, the term's `PTt`). -/
def metaWriter (tx : GoInterfaceOk) (TM : MetaCI → IProp GF) (PTi PTt : IProp GF) : IProp GF :=
  iprop(metaReader tx ⊤ TM TM iprop(True) ∗
    □ metaPutSpec tx schema.ciKeyBytes (fun m x => (x, m.2)) TM PTi ∗
    □ metaPutSpec tx schema.termKeyBytes (fun m x => (m.1, x)) TM PTt)

instance metaWriter_persistent (tx : GoInterfaceOk) (TM : MetaCI → IProp GF) (PTi PTt : IProp GF) :
    Persistent (metaWriter tx TM PTi PTt) := by
  unfold metaWriter; infer_instance

/-- (keepfix (c)) The raft-term key's state after `UnsafeUpdateConsistentIndexRaftTerm(tx, k, rt)` on `r`:
nothing if `k` or `rt` is 0, else `(k, rt)`. -/
def rtAfterSave (r : Option (w64 × w64)) (k rt : w64) : Option (w64 × w64) :=
  if k = W64 0 ∨ rt = W64 0 then r else some (k, rt)

/-- (keepfix (c)) **The raft-term key's put** of the batch transaction `tx`, whose meta keys and raft-term key are
`TMx m r` (the index and term keys `m`, the raft-term key's decoded value `r`): `UnsafePut(Meta,
consistentIndexRaftTerm, val)` of the 16 bytes `u64Be k ++ u64Be rt` (neither 0) makes the key `(k, rt)`; a put
token `PTr`. -/
def metaRtWriter (tx : GoInterfaceOk) (TMx : MetaCI → Option (w64 × w64) → IProp GF) (PTr : IProp GF) :
    IProp GF :=
  iprop(□ ∀ (b : GoInterface) (key val : GoSlice) (m : MetaCI) (r : Option (w64 × w64)) (k rt : w64),
    {{ globalAddr schema.Meta ↦□ b ∗ key ↦*□ schema.raftTermKeyBytes ∗ val ↦* (u64Be k ++ u64Be rt) ∗
        TMx m r ∗ PTr ∗ ⌜k ≠ W64 0 ∧ rt ≠ W64 0⌝ }}
      (App (App (App (Val #(methods tx.ty go!"UnsafePut" tx.v)) (Val #b)) (Val #key)) (Val #val))
    {{ RET #(); TMx m (some (k, rt)) }})

instance metaRtWriter_persistent (tx : GoInterfaceOk) (TMx : MetaCI → Option (w64 × w64) → IProp GF)
    (PTr : IProp GF) : Persistent (metaRtWriter tx TMx PTr) := by
  unfold metaRtWriter; infer_instance

/-- The two reads of `schema.UnsafeReadConsistentIndex` (the index; then, if it is not 0, the
term), continuing with `Ψ` of the pair it returns. -/
def readCIAU (E : CoPset) (View : MetaCI → IProp GF) (Ψ : MetaCI → IProp GF) : IProp GF :=
  readAU E View (fun m =>
    if m.1 = W64 0 then Ψ (W64 0, W64 0) else readAU E View (fun m' => Ψ (m.1, m'.2)))

/-- `readCIAU` with the values readable under `Acc`: after each read of a non-zero value, the
continuation lends `Acc` of the state it read to the value's decoding. -/
def readCIAUA (E : CoPset) (View : MetaCI → IProp GF) (Acc : MetaCI → IProp GF)
    (Ψ : MetaCI → IProp GF) : IProp GF :=
  readAU E View (fun m =>
    if m.1 = W64 0 then Ψ (W64 0, W64 0)
    else iprop(Acc m ∗ (Acc m -∗ readAU E View (fun m' =>
      if m'.2 = W64 0 then Ψ (m.1, m'.2) else iprop(Acc m' ∗ (Acc m' -∗ Ψ (m.1, m'.2)))))))

/-- A read's continuation can be weakened. -/
theorem readAU_wand (E : CoPset) (View : MetaCI → IProp GF) (Ψ Ψ' : MetaCI → IProp GF) :
    readAU E View Ψ ⊢ (∀ m, Ψ m -∗ Ψ' m) -∗ readAU E View Ψ' := by
  unfold readAU
  iintro HAU HΨ
  imod HAU with ⟨%m, Hv, HAU⟩
  imodintro
  iexists m
  iframe Hv
  iintro Hv
  imod HAU $$ Hv with HAU
  imodintro
  iapply HΨ $$ HAU

/-- `readCIAU`'s continuation can be weakened. -/
theorem readCIAU_wand (E : CoPset) (View : MetaCI → IProp GF) (Ψ Ψ' : MetaCI → IProp GF) :
    readCIAU E View Ψ ⊢ (∀ m, Ψ m -∗ Ψ' m) -∗ readCIAU E View Ψ' := by
  unfold readCIAU
  iintro HAU HΨ
  iapply readAU_wand $$ HAU
  iintro %m Hm
  by_cases h : m.1 = W64 0
  · simp only [h, ↓reduceIte]
    iapply HΨ $$ Hm
  · simp only [h, ↓reduceIte]
    iapply readAU_wand $$ Hm
    iintro %m' Hm'
    iapply HΨ $$ Hm'

/-- With nothing to hold for the values, `readCIAU` is `readCIAUA`. -/
theorem readCIAU_A (E : CoPset) (View : MetaCI → IProp GF) (Ψ : MetaCI → IProp GF) :
    readCIAU E View Ψ ⊢ readCIAUA E View (fun _ => iprop(True)) Ψ := by
  unfold readCIAU readCIAUA
  iintro HAU
  iapply readAU_wand $$ HAU
  iintro %m Hm
  by_cases h : m.1 = W64 0
  · simp only [h, ↓reduceIte]
    iexact Hm
  · simp only [h, ↓reduceIte]
    isplitr
    · itrivial
    iintro -
    iapply readAU_wand $$ Hm
    iintro %m' Hm'
    by_cases h' : m'.2 = W64 0
    · simp only [h', ↓reduceIte]
      iexact Hm'
    · simp only [h', ↓reduceIte]
      isplitr
      · itrivial
      iintro -
      iexact Hm'

/-- (b1-schema, 2026-12-04) A read whose continuation holds for every state read, from the view's opener. -/
theorem readAU_of_open (E : CoPset) (View : MetaCI → IProp GF) (Ψ : MetaCI → IProp GF) :
    metaViewOpen E View ⊢ (∀ m, Ψ m) -∗ readAU E View Ψ := by
  unfold metaViewOpen readAU
  iintro #Ho HΨ
  ihave Ho' := Ho
  imod Ho' with ⟨%m, Hv, Hcl⟩
  imodintro
  iexists m
  iframe Hv
  iintro Hv
  imod Hcl $$ Hv with -
  imodintro
  iapply HΨ

/-- (b1-schema, 2026-12-04) `readCIAU` from the view's opener, for a continuation that holds of every pair. -/
theorem readCIAU_of_open (E : CoPset) (View : MetaCI → IProp GF) (Ψ : MetaCI → IProp GF) :
    metaViewOpen E View ⊢ (∀ m, Ψ m) -∗ readCIAU E View Ψ := by
  iintro #Ho HΨ
  unfold readCIAU
  iapply readAU_of_open $$ Ho
  iintro %m
  by_cases h : m.1 = W64 0
  · simp only [h, ↓reduceIte]
    iapply HΨ
  · simp only [h, ↓reduceIte]
    iapply readAU_of_open $$ Ho
    iintro %m'
    iapply HΨ

/-- A continuation that may need `A` back, given `A`. -/
theorem acc_ite (c : Prop) [Decidable c] (A Ψ : IProp GF) :
    ⊢ A -∗ (A -∗ Ψ) -∗ if c then Ψ else iprop(A ∗ (A -∗ Ψ)) := by
  iintro HA HΨ
  split
  · iapply HΨ $$ HA
  · iframe HA HΨ

end defs

/-! ## Atomics on owned fields -/

section atomics
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : sync.atomic.Assumptions]

/-- `atomic.LoadUint64` of an owned field, as a plain triple. -/
theorem wp_LoadUint64_own (addr : Loc) (dq : DFrac) (v : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ addr ↦{dq} v }}
      (App (Val (@! sync.atomic.LoadUint64)) (Val #addr))
    {{ RET #v; addr ↦{dq} v }} := by
  iintro %Φ ⟨#Hpkg, Ha⟩ HΦ
  wp_apply_core sync.atomic.wp_LoadUint64 $$ [] [Ha HΦ]
  · iexact Hpkg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists v
  iframe Ha
  iintro Ha
  imod Hmask with -
  imodintro
  iapply HΦ $$ Ha

/-- `atomic.StoreUint64` to an owned field, as a plain triple. -/
theorem wp_StoreUint64_own (addr : Loc) (v0 v : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ addr ↦ v0 }}
      (App (App (Val (@! sync.atomic.StoreUint64)) (Val #addr)) (Val #v))
    {{ RET #(); addr ↦ v }} := by
  iintro %Φ ⟨#Hpkg, Ha⟩ HΦ
  wp_apply_core sync.atomic.wp_StoreUint64 $$ [] [Ha HΦ]
  · iexact Hpkg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists v0
  iframe Ha
  iintro Ha
  imod Hmask with -
  imodintro
  iapply HΦ $$ Ha

end atomics

end EtcdGrove
end Perennial
