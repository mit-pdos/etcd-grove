/-
The consistent index over the real backend (2026-10-13, unit 7). Lean-first (no Rocq
counterpart); see `notes/decisions.md`, "The consistent index over the real backend (unit 7)".

The consistent index's pre-commit hook (`cindex`'s `UnsafeSave`, through
`schema.UnsafeUpdateConsistentIndex`) is proved against an abstract batch transaction
(`metaWriter tx TM PTi PTt`, `InvCindex.lean`). Here that contract is derived from the real
backend's (`InvBackend.lean`), for a run of the pre-commit hook:

- **The hook's own keys** (`ciKeys P`): the backend's parameters make the consistent index's
  two keys in `Meta` the hook's own (`P.HK`, in a hook's bucket). Their values in the writer's
  contents are a ghost variable, half the batch lock's and half the client's (`hkOwn`): the
  server's batch-lock resource holds it (`metaTM γB P mm`: the client's half at contents whose
  meta keys are `mm`), so the stored meta keys are the protocol's `mm` (`InvApply.lean`'s
  `batchLockInv`) at every commit, whatever other sessions did in between.
- **A hook's run** (`hookTM γ P b st0 γi γt`): the batch lock held from the hook's state `st0`
  (`hookPre`: the hook's window and room for two puts), with the client's half, and the puts made
  so far (one token each, `γi` for the index, `γt` for the term: at most two puts,
  `P.hookMax ≥ 2`). A put may repeat a key of an earlier commit's hook (the write-back keeps the
  last: the fork's fix, `issues/etcd-backend-duplicate-put-stale-read.md`).
- **The reads** of the batch transaction (the `verify` check's `UnsafeReadConsistentIndex`)
  read the writer's contents; their slices are bbolt's, readable while the lock is held in the
  same bbolt transaction (`metaValsA` with `Acc := hookTM`).

(keepfix (c), 2026-11-28) The hook also puts the raft-term key (`consistentIndexRaftTerm`, a third hook key and
token, `hookTM`'s `γr` and raft-term state `r`), and the server's batch-lock resource is `metaTMR cl π γB P`: `metaTM`
with the raft-term key opened or tagged with the stored index (step 1: and non-zero; step 2: and certified, `srvRtCert`).

`ci_hook_backend` is the hook's triple in `hookFnSpec`'s shape for `ci.UnsafeSave`, the server's
batch-lock resource `batchLockInv γA (metaTMR cl γA.ph γB P)` as the hooks' resource; `ci_hookFnSpec` the
`hookFnSpec` of any function that runs `ci.UnsafeSave` on its argument. The reads of `ReadTx`
(`isMetaBackend`) stay a premise: they happen only while the index is 0, at the backend's start
(`NewConsistentIndex`, `SetBackend`), and the readers' view promises nothing of the hook's
buckets.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApply
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.BackendBridge
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafePut
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeRange
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__UnsafeSave
public import Perennial.Ghost.Token
public import Proof.go_etcd_io.etcd.server.v3.storage.InvHooks
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Image
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CIPair
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CommitSaveAuL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClaimNum

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.etcd.server.v3.storage backend

/-! ## The meta keys in bbolt's data -/

-- `encMeta` is `InvApply`'s (D67 step 2).

/-- **The stored term, as `schema.UnsafeReadConsistentIndex` reads it** (`schema/cindex.go:39-51`;
keepfix-d, 2026-11-27, approved): `0` when the `meta` bucket has no `term` key; otherwise its value's first 8
bytes, big-endian (`beToU64`, the inverse of `encMeta`'s `u64Be`). A value shorter than 8 bytes makes Go
panic, so any total choice there is sound. -/
def metaTermOf (D : Data) : w64 :=
  match dget D schema.metaName schema.termKeyBytes with
  | none => W64 0
  | some v => beToU64 (v.take 8)

/-- **The raft term saved with the consistent index, as `schema.UnsafeReadConsistentIndexRaftTerm` reads it**
(`schema/cindex.go:64-71`): `none` when the `meta` bucket has no `consistentIndexRaftTerm` key or its value is
not 16 bytes (Go's `ok = false`); else the index it was saved with and the term, each 8 bytes big-endian. -/
def metaRaftTermOf (D : Data) : Option (w64 × w64) :=
  match dget D schema.metaName schema.raftTermKeyBytes with
  | some v => if v.length = 16 then some (beToU64 (v.take 8), beToU64 (v.drop 8)) else none
  | none => none

-- `claimNum`, `claimNum_enc`: `ClaimNum.lean` (2026-12-14).

/-- bbolt's data holds the meta keys `m`. -/
def metaIs (S : Data) (m : MetaCI) : Prop :=
  dget S schema.metaName schema.ciKeyBytes = encMeta m.1 ∧
    dget S schema.metaName schema.termKeyBytes = encMeta m.2

/-- (keepfix-d) The stored term of data holding the meta keys `m` is `m.2`. -/
theorem metaTermOf_of_metaIs {S : Data} {m : MetaCI} (h : metaIs S m) : metaTermOf S = m.2 := by
  unfold metaTermOf
  rw [h.2]
  unfold encMeta
  by_cases h0 : m.2 = W64 0
  · rw [if_pos h0, h0]
  · rw [if_neg h0]
    simp only
    rw [List.take_of_length_le (Nat.le_of_eq (u64Be_length _)), beToU64_u64Be]

/-- (#102 item 11 stage 2, 2026-12-22) Every value in `Meta` of data holding meta keys and an accepted stored storage
version is one `kbHV` accepts. -/
theorem kbHV_of_metaIs {D : Data} {m : MetaCI} (h : metaIs D m) (hsv : mvcc.svKeyOk D) {k v : GoString}
    (hv : dget D schema.metaName k = some v) : mvcc.kbHV k v := by
  refine ⟨?_, fun hk' => hsv v (hk' ▸ hv)⟩
  rintro (rfl | rfl)
  · rw [h.1] at hv
    unfold encMeta at hv
    split at hv
    · cases hv
    · rename_i h0
      exact ⟨m.1, h0, (Option.some.inj hv).symm⟩
  · rw [h.2] at hv
    unfold encMeta at hv
    split at hv
    · cases hv
    · rename_i h0
      exact ⟨m.2, h0, (Option.some.inj hv).symm⟩

/-- **Data holding the meta keys `m` has a real instance's well-formed hook values** (the
backend-model predicate stage, part 2, 2026-12-05): `KBReal.P`'s hook keys are `Meta`'s, and its
consistent index and term are absent or a nonzero `u64Be` (`encMeta`), what `kbHV` asks; so the
constructor's bit `hvWInit` is `true` at the server's every open (`hvWInit_of_wf`). (#102 item 11 stage 2,
2026-12-22) The stored storage version, value-checked too, is bounded by the data's own row (`mvcc.svKeyOk`): a fresh
file's (`svKeyOk_of_metaEmpty`), or its image's certificate's. -/
theorem KBReal_hvWfD_of_metaIs (d : mvcc.KBReal) {D : Data} {m : MetaCI} (h : metaIs D m) (hsv : mvcc.svKeyOk D) :
    hvWfD (mvcc.KBReal.P d) D := by
  unfold hvWfD entWfD hvEnt
  intro n k v hv hk
  by_cases hn : n = schema.metaName
  · subst hn
    exact kbHV_of_metaIs h hsv hv
  · exact mvcc.KBReal.P_hv_of_ne d hn hk

/-- The backend's parameters make the consistent index's three keys in `Meta` the hook's own
(`Meta` in the table, a hook's bucket, the index, term and (keepfix (c)) raft-term keys `HK`), with room for
the hook's three puts, and (D22, 2026-10-23) `Meta` not a tracked bucket (`RB`). -/
def ciKeys (P : BParams) : Prop :=
  P.has mvcc.metaBI ∧ P.HB schema.metaName = true ∧ 3 ≤ P.hookMax ∧
    P.HK schema.metaName schema.ciKeyBytes = true ∧ P.HK schema.metaName schema.termKeyBytes = true ∧
    P.HK schema.metaName schema.raftTermKeyBytes = true ∧
    P.RB schema.metaName = false ∧
    (∀ k v, mvcc.kbHV k v → P.HV k v)

theorem ci_ne_term : schema.ciKeyBytes ≠ schema.termKeyBytes := by decide
theorem ci_ne_rt : schema.ciKeyBytes ≠ schema.raftTermKeyBytes := by decide
theorem term_ne_rt : schema.termKeyBytes ≠ schema.raftTermKeyBytes := by decide

theorem ciKeys_hk {P : BParams} (hP : ciKeys P) {k : GoString}
    (hk : k = schema.ciKeyBytes ∨ k = schema.termKeyBytes) : P.hk schema.metaName k = true := by
  unfold BParams.hk
  rcases hk with rfl | rfl
  · rw [hP.2.1, hP.2.2.2.1]
  · rw [hP.2.1, hP.2.2.2.2.1]

/-- (keepfix (c)) The raft-term key is the hook's own. -/
theorem ciKeys_hk_rt {P : BParams} (hP : ciKeys P) : P.hk schema.metaName schema.raftTermKeyBytes = true := by
  unfold BParams.hk
  rw [hP.2.1, hP.2.2.2.2.2.1]

/-- A data whose `Meta` bucket is absent or empty has no key in it. -/
theorem dget_meta_of_empty {D : Data} (he : (D.lookup schema.metaName).getD ∅ = ∅) (k : GoString) :
    dget D schema.metaName k = none := by
  unfold dget
  cases h : D.lookup schema.metaName with
  | none => rfl
  | some b =>
    rw [h] at he
    simp only [Option.getD_some] at he
    subst he
    simp [GMap.lookup_empty]

/-- (#102 item 11 stage 2, 2026-12-22) A fresh file stores no storage version. -/
theorem svKeyOk_of_metaEmpty {D : Data} (he : (D.lookup schema.metaName).getD ∅ = ∅) : mvcc.svKeyOk D := by
  intro v hv
  rw [show go_etcd_io.etcd.server.v3.storage.schema.metaName = schema.metaName from rfl, dget_meta_of_empty he] at hv
  cases hv

/-- (#102 item 11 stage 2, 2026-12-22) **Well-formed hook values bound the stored storage version**: the way back of
`KBReal_hvWfD_of_metaIs`, by which a backend's value bit gives the row of a certificate of its data. -/
theorem svKeyOk_of_hvWfD (d : mvcc.KBReal) {D : Data} (h : hvWfD (mvcc.KBReal.P d) D) : mvcc.svKeyOk D := by
  intro v hv
  have hk : (mvcc.KBReal.P d).hvk go_etcd_io.etcd.server.v3.storage.schema.metaName go!"storageVersion" = true := by
    simp only [backend.BParams.hvk, mvcc.KBReal.P, backend.svKey]; decide
  exact ((h _ _ _ hv hk : mvcc.kbHV _ v)).2 rfl

/-- (#102 item 11 stage 2, 2026-12-22) A real instance's parameters fit data holding meta keys and an accepted stored
storage version: what an open asks. -/
theorem KBReal_WfAt (d : mvcc.KBReal) {D : Data} {m : MetaCI} (hWf : d.P.Wf) (h : metaIs D m) (hsv : mvcc.svKeyOk D) :
    d.P.WfAt D := ⟨hWf, fun _ => KBReal_hvWfD_of_metaIs d h hsv⟩

/-- **A fresh file's meta keys** (2026-11-01, "bootOk's boot metadata"): with `Meta` absent or
empty, the meta keys read as `(0, 0)` only (`bootOk`'s `HmEmpty` and `Hm0`). -/
theorem m0_of_metaEmpty {D : Data} {m : MetaCI} (he : (D.lookup schema.metaName).getD ∅ = ∅)
    (hm : metaIs D m) : m = (W64 0, W64 0) := by
  have henc : ∀ x : w64, encMeta x = none → x = W64 0 := by
    intro x hx; unfold encMeta at hx; split at hx
    · assumption
    · cases hx
  obtain ⟨h1, h2⟩ := hm
  rw [dget_meta_of_empty he] at h1 h2
  exact Prod.ext (henc _ h1.symm) (henc _ h2.symm)

/-- **A fresh file records no compaction** (2026-11-01, "bootOk's boot metadata"): `bootOk`'s
`HmEmpty` gives what was its `HnoCmp`. -/
theorem noCmpData_of_metaEmpty {D : Data} (he : (D.lookup schema.metaName).getD ∅ = ∅) :
    mvcc.noCmpData D :=
  ⟨dget_meta_of_empty he _, dget_meta_of_empty he _⟩

/-- The hook's own keys determine the meta keys. -/
theorem metaIs_of_hkData {P : BParams} (hP : ciKeys P) {S S' : Data} {m : MetaCI}
    (h : hkData P S = hkData P S') (hm : metaIs S m) : metaIs S' m := by
  have hl := fun k => congrArg (fun d => GMap.lookup d (schema.metaName, k)) h
  have h1 := hl schema.ciKeyBytes
  have h2 := hl schema.termKeyBytes
  simp only [hkData_lookup, ciKeys_hk hP (Or.inl rfl), ciKeys_hk hP (Or.inr rfl),
    ↓reduceIte] at h1 h2
  exact ⟨h1 ▸ hm.1, h2 ▸ hm.2⟩

/-- (I-L; D67 step 2c) **Data holding the meta keys `m` has hook keys holding `m`** (`ciKeys`: the index and term
keys are the hook's own). -/
theorem hkMetaIs_of_metaIs {P : BParams} (hP : ciKeys P) {S : Data} {m : MetaCI} (h : metaIs S m) :
    hkMetaIs (hkData P S) m := by
  unfold hkMetaIs
  simp only [hkData_lookup, ciKeys_hk hP (Or.inl rfl), ciKeys_hk hP (Or.inr rfl), ↓reduceIte]
  exact h

-- `claimOfP`: `ClaimNum.lean` (2026-12-14).

theorem claimOfP_of_hkData {P : BParams} {S S' : Data} (h : hkData P S = hkData P S') :
    claimOfP P S' = claimOfP P S := by
  unfold claimOfP; rw [h]

theorem claimOfP_congr {P : BParams} {S S' : Data}
    (h : dget S' schema.metaName schema.leasePrimaryClaimKeyBytes =
      dget S schema.metaName schema.leasePrimaryClaimKeyBytes) :
    claimOfP P S' = claimOfP P S := by
  unfold claimOfP; rw [hkData_lookup, hkData_lookup, h]

theorem claimOfP_hk {P : BParams} (hk : P.hk schema.metaName schema.leasePrimaryClaimKeyBytes = true) (S : Data) :
    claimOfP P S = claimNum (dget S schema.metaName schema.leasePrimaryClaimKeyBytes) := by
  unfold claimOfP; rw [hkData_lookup, if_pos hk]

theorem claimOfP_none {P : BParams} {S : Data}
    (h : dget S schema.metaName schema.leasePrimaryClaimKeyBytes = none) : claimOfP P S = W64 0 := by
  unfold claimOfP; rw [hkData_lookup, h]; split <;> rfl

/-- (claim tie step 4, A3) Data with an empty `Meta` bucket holds no claim. -/
theorem claimNum_metaEmpty {D : Data} (he : (D.lookup schema.metaName).getD ∅ = ∅) :
    claimNum (dget D schema.metaName schema.leasePrimaryClaimKeyBytes) = W64 0 := by
  unfold dget
  cases h : D.lookup schema.metaName with
  | none => rfl
  | some m =>
    rw [h] at he; simp only [Option.getD_some] at he; subst he; rfl

/-- (claim tie step 4, A3) The claim key is a hook key of every real instance (`KBReal.P`, since A2a). -/
theorem KBReal_claimHk (d : mvcc.KBReal) :
    (mvcc.KBReal.P d).hk schema.metaName schema.leasePrimaryClaimKeyBytes = true := by
  unfold BParams.hk; simp only [mvcc.KBReal.P]; decide

/-- (claim tie step 4, A3) `claimOfP` at a real instance is the claim key's number. -/
theorem claimOfP_KB (d : mvcc.KBReal) (S : Data) :
    claimOfP (mvcc.KBReal.P d) S = claimNum (dget S schema.metaName schema.leasePrimaryClaimKeyBytes) :=
  claimOfP_hk (KBReal_claimHk d) S

/-- (keepfix (c)) The hook's own keys determine the raft-term key. -/
theorem metaRaftTermOf_of_hkData {P : BParams} (hP : ciKeys P) {S S' : Data}
    (h : hkData P S = hkData P S') : metaRaftTermOf S' = metaRaftTermOf S := by
  have h3 := congrArg (fun d => GMap.lookup d (schema.metaName, schema.raftTermKeyBytes)) h
  simp only [hkData_lookup, ciKeys_hk_rt hP, ↓reduceIte] at h3
  unfold metaRaftTermOf
  rw [h3]

/-- (I-CU; W68) The hook keys' raft-term key is the data's (`hkcRt`'s `hkRk` of `hkData`). -/
theorem hkRk_hkData {P : BParams} (hP : ciKeys P) (S : Data) : hkRk (hkData P S) = metaRaftTermOf S := by
  unfold hkRk metaRaftTermOf
  simp only [hkData_lookup, ciKeys_hk_rt hP, ↓reduceIte]
  rfl

/-! ## A run of the pre-commit hook -/

/-- The batch lock's state `st` after a run of the hook from `st0` has put the index (`ui`),
the term (`ut`) and (keepfix (c)) the raft term (`ur`), each at most once: only the writer's contents and the
write buffer's `Meta` bucket changed, one pending operation per put. -/
def hookRun (P : BParams) (st0 st : BSess) (ui ut ur : Bool) : Prop :=
  st.C = st0.C ∧ st.R = st0.R ∧ sData P st.S = sData P st0.S ∧ rbData P st.S = rbData P st0.S ∧
  (∀ n i, P.BT.lookup n = some i → P.HB n = false → bkOf st.W.bks i = bkOf st0.W.bks i) ∧
  sint.Z st.pend = sint.Z st0.pend + (if ui then 1 else 0) + (if ut then 1 else 0) +
    (if ur then 1 else 0) ∧
  st.ndel = st0.ndel ∧ (st.tx = st0.tx ∧ st.nm = st0.nm) ∧
  (st.cnt = st0.cnt ∧ st.dl = st0.dl ∧ st.win = st0.win ∧ trkKept P st0 st) ∧
  fkVals st.S = fkVals st0.S ∧
  dget st.S schema.metaName schema.leasePrimaryClaimKeyBytes =
    dget st0.S schema.metaName schema.leasePrimaryClaimKeyBytes

theorem hookRun_refl (P : BParams) (st0 : BSess) :
    hookRun P st0 st0 false false false :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, by simp, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl,
    fun _ _ _ _ => rfl, fun _ _ => rfl, rfl⟩, rfl, rfl⟩

/-- A run of the hook is a hook step (at most three puts). -/
theorem hookStep_of_run {P : BParams} (hP : ciKeys P) {st0 st : BSess} {ui ut ur : Bool}
    (h : hookRun P st0 st ui ut ur) : hookStep P st0 st := by
  obtain ⟨hC, hR, hS, hB, hW, hp, hn, htx, hc, -, -⟩ := h
  have h2 := hP.2.2.1
  refine ⟨hC, hR, hS, hB, hW, ?_, ?_, by rw [hn]; exact Int.le_refl _, htx.1, hc.1,
    by rw [hc.2.1], hc.2.2.1, hc.2.2.2⟩
  · rw [hp]; split <;> split <;> split <;> omega
  · rw [hp]; split <;> split <;> split <;> omega

/-- A put of one of the consistent index's keys, not put before in this run, continues it. -/
theorem hookRun_put {P : BParams} (hPw : P.Wf) (hP : ciKeys P) {st0 st : BSess} {ui ut ur : Bool}
    {kb vb : GoString} (h : hookRun P st0 st ui ut ur) (hpend : sint.Z st.pend + 1 < 2 ^ 58)
    (hk : (kb = schema.ciKeyBytes ∧ ui = false) ∨ (kb = schema.termKeyBytes ∧ ut = false) ∨
      (kb = schema.raftTermKeyBytes ∧ ur = false)) :
    hookRun P st0 (st.put mvcc.metaBI kb vb false) (ui || decide (kb = schema.ciKeyBytes))
      (ut || decide (kb = schema.termKeyBytes)) (ur || decide (kb = schema.raftTermKeyBytes)) := by
  obtain ⟨hC, hR, hS, hB, hW, hp, hn, htx, hc, hfk, hclm⟩ := h
  have hpz : sint.Z (st.pend + W64 1) = sint.Z st.pend + 1 := by word
  refine ⟨hC, hR, ?_, ?_, ?_, ?_, hn, htx, ⟨hc.1, hc.2.1, hc.2.2.1,
    trkKept_put_other hPw hP.1 hP.2.2.2.2.2.2.1 hc.2.2.2⟩, ?_, ?_⟩
  · show sData P (st.S.insert mvcc.metaBI.name ((bktOf st.S mvcc.metaBI.name).insert kb vb)) = _
    rw [storage.sData_put_HB (n := mvcc.metaBI.name) hP.2.1]; exact hS
  · rw [rbData_put_other _ _ _ _ _ hP.2.2.2.2.2.2.1]; exact hB
  · intro n i hni hHB
    show bkOf (wbAdd st.W.bks mvcc.metaBI.id (kb, vb)) i = _
    rw [bkOf_wbAdd]
    split
    · rename_i he
      subst he
      have : n = mvcc.metaBI.name := hPw.1 _ _ _ hni hP.1
      subst this
      have h1 : P.HB mvcc.metaBI.name = true := hP.2.1
      rw [h1] at hHB; cases hHB
    · exact hW n i hni hHB
  · show sint.Z (st.pend + W64 1) = _
    rw [hpz, hp]
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases ut <;> cases ur <;> simp [ci_ne_term, ci_ne_rt] <;> omega
    · cases ui <;> cases ur <;> simp [ci_ne_term.symm, term_ne_rt] <;> omega
    · cases ui <;> cases ut <;> simp [ci_ne_rt.symm, term_ne_rt.symm] <;> omega
  · unfold fkVals at hfk ⊢
    simp only [BSess.put]
    rw [dget_put, dget_put]
    rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have h1 : schema.ciKeyBytes ≠ go!"finishedCompactRev" := by decide
      have h2 : schema.ciKeyBytes ≠ go!"scheduledCompactRev" := by decide
      simp only [h1, h2, and_false, ↓reduceIte]; exact hfk
    · have h1 : schema.termKeyBytes ≠ go!"finishedCompactRev" := by decide
      have h2 : schema.termKeyBytes ≠ go!"scheduledCompactRev" := by decide
      simp only [h1, h2, and_false, ↓reduceIte]; exact hfk
    · have h1 : schema.raftTermKeyBytes ≠ go!"finishedCompactRev" := by decide
      have h2 : schema.raftTermKeyBytes ≠ go!"scheduledCompactRev" := by decide
      simp only [h1, h2, and_false, ↓reduceIte]; exact hfk
  · simp only [BSess.put]
    rw [dget_put]
    rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have h1 : schema.ciKeyBytes ≠ schema.leasePrimaryClaimKeyBytes := by decide
      simp only [h1, and_false, ↓reduceIte]; exact hclm
    · have h1 : schema.termKeyBytes ≠ schema.leasePrimaryClaimKeyBytes := by decide
      simp only [h1, and_false, ↓reduceIte]; exact hclm
    · have h1 : schema.raftTermKeyBytes ≠ schema.leasePrimaryClaimKeyBytes := by decide
      simp only [h1, and_false, ↓reduceIte]; exact hclm

/-- The meta keys after a put of the index. -/
theorem metaIs_put_ci {S : Data} {m : MetaCI} {x : w64} (h : metaIs S m) (hx : x ≠ W64 0) :
    metaIs (S.insert schema.metaName ((bktOf S schema.metaName).insert schema.ciKeyBytes (u64Be x)))
      (x, m.2) := by
  unfold metaIs encMeta at *
  constructor
  · rw [dget_put]; dsimp only; rw [if_pos ⟨rfl, rfl⟩, if_neg hx]
  · rw [dget_put]; dsimp only; rw [if_neg (fun h' => ci_ne_term h'.2)]
    exact h.2

/-- The meta keys after a put of the term. -/
theorem metaIs_put_term {S : Data} {m : MetaCI} {x : w64} (h : metaIs S m) (hx : x ≠ W64 0) :
    metaIs (S.insert schema.metaName ((bktOf S schema.metaName).insert schema.termKeyBytes (u64Be x)))
      (m.1, x) := by
  unfold metaIs encMeta at *
  constructor
  · rw [dget_put]; dsimp only; rw [if_neg (fun h' => ci_ne_term h'.2.symm)]
    exact h.1
  · rw [dget_put]; dsimp only; rw [if_pos ⟨rfl, rfl⟩, if_neg hx]

/-- (keepfix (c)) The meta keys after a put of the raft-term key. -/
theorem metaIs_put_rt {S : Data} {m : MetaCI} {v : GoString} (h : metaIs S m) :
    metaIs (S.insert schema.metaName ((bktOf S schema.metaName).insert schema.raftTermKeyBytes v)) m := by
  unfold metaIs at *
  constructor
  · rw [dget_put]; (try dsimp only); rw [if_neg (fun h' => ci_ne_rt h'.2.symm)]; exact h.1
  · rw [dget_put]; (try dsimp only); rw [if_neg (fun h' => term_ne_rt h'.2.symm)]; exact h.2

/-- (keepfix (c)) The raft-term key after a put of another key of `Meta`. -/
theorem metaRaftTermOf_put_other {S : Data} {k v : GoString} (hk : k ≠ schema.raftTermKeyBytes) :
    metaRaftTermOf (S.insert schema.metaName ((bktOf S schema.metaName).insert k v)) = metaRaftTermOf S := by
  unfold metaRaftTermOf
  rw [dget_put]; (try dsimp only); rw [if_neg (fun h' => hk h'.2)]

/-- (keepfix (c)) The raft-term key after its put of `index ++ raftTerm`. -/
theorem metaRaftTermOf_put_rt {S : Data} (k rt : w64) :
    metaRaftTermOf (S.insert schema.metaName ((bktOf S schema.metaName).insert schema.raftTermKeyBytes
      (u64Be k ++ u64Be rt))) = some (k, rt) := by
  unfold metaRaftTermOf
  rw [dget_put]; (try dsimp only); rw [if_pos ⟨rfl, rfl⟩]
  have h8 : (u64Be k).length = 8 := u64Be_length k
  have h8' : (u64Be rt).length = 8 := u64Be_length rt
  simp only [List.length_append, h8, h8', List.take_left' h8, List.drop_left' h8, beToU64_u64Be,
    if_true]

/-- The meta keys after `metaAfterSave` are the mirror's: its index part is the protocol's. -/
theorem metaAfterSave_fst (m : MetaCI) (k t : w64) :
    (metaAfterSave m k t).1 = if k = W64 0 then m.1 else k := by
  unfold metaAfterSave
  by_cases h : k = W64 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- (#102 item 11 stage 2, 2026-12-22) **The committed data's stored storage version is accepted**, at every commit point
of a real instance's backend: the row its certificate needs. -/
theorem obsInX_svKeyOk (d : mvcc.KBReal) (W Pk : IProp GF) (S : Data) (X : VData) :
    obsInX (GF := GF) d.γB d.P W Pk S X ⊢ ⌜mvcc.svKeyOk S⌝ := by
  iintro Ho
  ihave %h := obsInX_hvWf d.γB d.P W Pk S X rfl $$ Ho
  ipureintro; exact svKeyOk_of_hvWfD d h

/-- The batch transaction `t` as an interface value. -/
abbrev btIface (t : Loc) : GoInterfaceOk := ⟨go.GoType.PointerType batchTxBuffered.ty, #t⟩

/-- The server's meta-keys resource over the real backend: the client's half of the hook's own
keys, at contents whose meta keys are `m`. -/
def metaTM (γ : BNames) (P : BParams) (m : MetaCI) : IProp GF :=
  iprop(∃ S : Data, hkOwn γ (hkData P S) ∗ ⌜metaIs S m⌝)

/-- The meta-keys resource agrees with the batch lock's state. -/
theorem metaTM_agree (γ : BNames) {P : BParams} (hP : ciKeys P) (b : Loc) (st : BSess)
    (m : MetaCI) :
    batchLocked (GF := GF) γ P b st ∗ metaTM γ P m ⊢
      batchLocked γ P b st ∗ hkOwn γ (hkData P st.S) ∗ ⌜metaIs st.S m⌝ := by
  unfold metaTM
  iintro ⟨Hl, %S, Hk, %Hm⟩
  icases batchLocked_hk γ P b st _ $$ [$Hl $Hk] with ⟨Hl, Hk, %Heq⟩
  rw [Heq]
  iframe Hl Hk
  ipureintro
  exact metaIs_of_hkData hP Heq Hm

/-- (claim tie step 4, ledger 2026-12-08) **The batch lock's half of the backend's claim ghost** `π.ck`, at the claim
number `P`'s hook keys see in the data `S` (`metaTMR`'s row). -/
def metaCk (π : ApplyPhys) (P : BParams) (S : Data) : IProp GF :=
  dghostVar π.ck (DFrac.own (1 : Qp).half) (claimOfP P S)

/-- A whole `dghostVar` is its two halves (the claim ghost's allocation). -/
theorem ck_halves (γ : GName) (a : w64) :
    dghostVar (GF := GF) γ (DFrac.own 1) a ⊢
      dghostVar γ (DFrac.own (1 : Qp).half) a ∗ dghostVar γ (DFrac.own (1 : Qp).half) a := by
  have h := dghostVar_split (GF := GF) γ a (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)
  rw [DFrac.op_own, Qp.half_add_half] at h
  exact wand_entails h

/-- (keepfix (c)) **The server's meta-keys resource**: `metaTM`'s (the client's half of the hook's own keys, at
contents `S` whose index and term keys are `m`) and the raft-term key of `S`: the one the backend was opened with
(`π.rk0`) while the stored index is the opened one, or tagged with the stored index `m.1` and a non-zero raft term.
(Step 2 adds the certificate `□ srvRtCert cl m.1 rt` to the tagged case.) (d6 §13.10, review (c2)'s D2,
2026-12-05) And the caller's row `Ir`, which no save reads: the hooks frame it. (d6 step 4a) And the caller's
index-indexed resource `Q m.1` (default `True`), which the hooks move up along the stored index
(`metaTMR_after_save`'s `hQ`). (I-L, ledger 2026-12-12 "the batch lock's floor as a fixed row of `metaTMR`") And,
whatever `Q` is, the lock generation's floor `srvLockQ π.q m.1` (the stored index's authority, moved up by every save;
`kbIcLaw_floor` reads it). -/
def metaTMR (cl : Cluster) (π : ApplyPhys) (γ : BNames) (P : BParams) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True)) (m : MetaCI) : IProp GF :=
  iprop((∃ S : Data, hkOwn γ (hkData P S) ∗ ⌜metaIs S m⌝ ∗
    -- (claim tie step 4, ledger 2026-12-08) the claim key's number, the batch lock's half of the backend's `π.ck`
    dghostVar π.ck (DFrac.own (1 : Qp).half) (claimOfP P S) ∗
    -- (keepfix (c), S5) the stored pair is a committed entry (the saving triple's `srvCIPair`)
    (⌜m.1 = W64 0⌝ ∨ □ srvCIPair cl m.1 m.2) ∗
    (⌜m.1 = π.m0.1 ∧ metaRaftTermOf S = π.rk0⌝ ∨
     -- (I-CU; W68) a tagged key was saved at a non-zero raft term: the history cell is shot
     ∃ rt : w64, ⌜metaRaftTermOf S = some (m.1, rt) ∧ rt ≠ W64 0⌝ ∗ rsSet π.rs)) ∗ Ir ∗
    -- (I-L, backend-il lead 13) the lock generation's floor at the stored index, a fixed row
    (srvLockQ π.q m.1 ∗ Q m.1))

/-- (keepfix (c)) `metaTMR`'s rows of the stored pair `m` and the raft-term key `r` (persistent). -/
def metaRkOk (cl : Cluster) (π : ApplyPhys) (m : MetaCI) (r : Option (w64 × w64)) : IProp GF :=
  iprop((⌜m.1 = W64 0⌝ ∨ □ srvCIPair cl m.1 m.2) ∗
    (⌜m.1 = π.m0.1 ∧ r = π.rk0⌝ ∨ ∃ rt : w64, ⌜r = some (m.1, rt) ∧ rt ≠ W64 0⌝ ∗ rsSet π.rs))

instance metaRkOk_persistent (cl : Cluster) (π : ApplyPhys) (m : MetaCI) (r : Option (w64 × w64)) :
    Persistent (metaRkOk (GF := GF) cl π m r) := by
  unfold metaRkOk; infer_instance

theorem metaTMR_unfold (cl : Cluster) (π : ApplyPhys) (γ : BNames) (P : BParams) (Ir : IProp GF)
    (Q : w64 → IProp GF) (m : MetaCI) :
    metaTMR (GF := GF) cl π γ P Ir Q m =
      iprop((∃ S : Data, hkOwn γ (hkData P S) ∗ ⌜metaIs S m⌝ ∗ metaCk π P S ∗ metaRkOk cl π m (metaRaftTermOf S)) ∗
        Ir ∗
        (srvLockQ π.q m.1 ∗ Q m.1)) := by
  unfold metaTMR metaRkOk metaCk; rfl

/-- (keepfix (c)) The meta-keys resource agrees with the batch lock's state. -/
theorem metaTMR_agree (cl : Cluster) (π : ApplyPhys) (γ : BNames) {P : BParams} (hP : ciKeys P) (b : Loc)
    (st : BSess) (m : MetaCI) (Ir : IProp GF := iprop(True)) (Q : w64 → IProp GF := fun _ => iprop(True)) :
    batchLocked (GF := GF) γ P b st ∗ metaTMR cl π γ P Ir Q m ⊢
      batchLocked γ P b st ∗ hkOwn γ (hkData P st.S) ∗ ⌜metaIs st.S m⌝ ∗ metaCk π P st.S ∗
        metaRkOk cl π m (metaRaftTermOf st.S) ∗ Ir ∗ (srvLockQ π.q m.1 ∗ Q m.1) := by
  rw [metaTMR_unfold]
  iintro ⟨Hl, ⟨%S, Hk, %Hm, Hck, #Hr⟩, HIr⟩
  icases batchLocked_hk γ P b st _ $$ [$Hl $Hk] with ⟨Hl, Hk, %Heq⟩
  rw [Heq]
  iframe Hl Hk
  unfold metaCk
  rw [← metaRaftTermOf_of_hkData hP Heq, ← claimOfP_of_hkData Heq]
  iframe Hck Hr HIr
  ipureintro
  exact metaIs_of_hkData hP Heq Hm

/-- (2026-12-14, #92 7696846918; ledger "The lease-primary claim write is generic in the batch lock's data family") The
batch lock's data family: `metaTMR cl`'s shape (`π γB P Ir Q mm`), what `srvBeHooked`'s `TMs` ranges over. -/
abbrev TMFam (GF : BundledGFunctors) : Type :=
  ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF

/-- (2026-12-14, #92 7696846918) **The claim write's law of a data family `TMs`**: under the batch lock at `st`, the
row at `mm` opens to the hook keys' client half at `st.S`, `mm` its meta keys and the batch lock's half of the claim
ghost at `st.S`, with a continuation that repacks the row at `mm` from the hook keys and the claim ghost at any `S1`
with the same meta keys and raft-term key (`ApplyLeasePrimary`'s claim put). (codex-1 #92 7697480445) Under a
persistent premise `□ R` (default `True`) that `srvBeHookedAny` carries: e.g. publication, before which a fresh
startup's family keeps the claim key absent. -/
def tmClaimLaw (TMs : TMFam GF) (R : IProp GF := iprop(True)) : Prop :=
  ∀ (π : ApplyPhys) (γB : BNames) (P : BParams) (Ir : IProp GF) (Q : w64 → IProp GF), ciKeys P →
  ∀ (b : Loc) (st : BSess) (mm : MetaCI),
    iprop(□ R ∗ batchLocked (GF := GF) γB P b st ∗ TMs π γB P Ir Q mm) ⊢
      iprop(batchLocked γB P b st ∗ hkOwn γB (hkData P st.S) ∗ ⌜metaIs st.S mm⌝ ∗ metaCk π P st.S ∗
        (∀ S1 : Data, hkOwn γB (hkData P S1) -∗ ⌜metaIs S1 mm⌝ -∗
          ⌜metaRaftTermOf S1 = metaRaftTermOf st.S⌝ -∗ metaCk π P S1 -∗ TMs π γB P Ir Q mm))

/-- `metaTMR cl` (`srvBeHooked`'s default `TMs`) has the claim write's law (`metaTMR_agree`, `metaTMR_unfold`). -/
theorem metaTMR_claimLaw (cl : Cluster) : tmClaimLaw (GF := GF) (@metaTMR _ _ _ _ _ cl) := by
  intro π γB P Ir Q hP b st mm
  iintro ⟨-, H⟩
  icases metaTMR_agree cl π γB hP b st mm Ir Q $$ H with ⟨Hlk, Hhk, %Hmm, HLck, #Hrk, HIrQ⟩
  iframe Hlk Hhk HLck
  isplitr
  · ipureintro; exact Hmm
  iintro %S1 Hhk1 %Hm1 %Hr1 HLck1
  rw [metaTMR_unfold]
  isplitl [Hhk1 HLck1]
  · iexists S1
    iframe Hhk1 HLck1
    isplitr
    · ipureintro; exact Hm1
    rw [Hr1]
    iexact Hrk
  · iexact HIrQ

/-- (d6 step 4a) The default `Q`'s mover. -/
theorem metaTMR_Q_true :
    ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ (iprop(True) : IProp GF) ==∗ iprop(True)) := by
  iintro !> %_ %_ %_ _; imodintro; itrivial

/-- (keepfix (c)) **The meta-keys resource after a save** of `(k, tm, rtm)` with the pair predicate:
nothing written for `k = 0`; else both keys tagged with `k`, the pair committed. A committed entry's term is not 0
(the save keeps the stored term when it is; `srvTermPos`, from raft's API, with the cluster's non-empty boot
log). (bootstrap restart S4-A, 2026-12-02) A save at raft term 0 (`rtm = 0`) leaves the raft-term key, which
is then the right one for `k` because `k` is the backend's opened index and its stored index (`hb`: what
`srvCIP`'s boot case gives a registered hook, `hook_pairP`); until then the save took `srvCITriple0`'s
`rtm ≠ 0`. -/
theorem metaTMR_after_save (cl : Cluster) (π : ApplyPhys) (γ : BNames) (P : BParams) (mm : MetaCI)
    (k tm rtm : w64) (S' : Data) (r : Option (w64 × w64))
    (hm : metaIs S' (metaAfterSave mm k tm)) (hr : metaRaftTermOf S' = rtAfterSave r k rtm)
    (hb : k ≠ W64 0 → rtm = W64 0 → k = π.m0.1 ∧ mm.1 = k)
    (hk : k ≠ W64 0 → uint.Z mm.1 ≤ uint.Z k) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true) :
    srvTermPos (GF := GF) cl -∗ hkOwn γ (hkData P S') -∗ metaCk π P S' -∗ metaRkOk cl π mm r -∗
      (⌜k = W64 0⌝ ∨ □ srvCIPair cl k tm) -∗
      -- (I-CU; W68) `UnsafeSave`'s part of the history cell at the raft term it saved
      rsP π.rs rtm -∗ (Ir ∗ (srvLockQ π.q mm.1 ∗ Q mm.1)) ={⊤}=∗
        metaTMR cl π γ P Ir Q (metaAfterSave mm k tm) := by
  rw [metaTMR_unfold]
  unfold srvTermPos
  iintro #Htp Hk Hck #Hr #HP #Hrs ⟨HIr, HL, HQ⟩
  rw [metaAfterSave_fst]
  by_cases h0 : k = W64 0
  · have hma : metaAfterSave mm k tm = mm := by unfold metaAfterSave; rw [if_pos h0]
    have hra : rtAfterSave r k rtm = r := by unfold rtAfterSave; rw [if_pos (Or.inl h0)]
    rw [if_pos h0]
    imodintro
    iframe HIr HL HQ
    iexists S'
    iframe Hk Hck
    isplitr; · ipureintro; exact hm
    rw [hma, hr, hra]
    iexact Hr
  · icases HP with (%H0 | #Hpair)
    · exact absurd H0 h0
    imod Htp $$ %k %tm Hpair with %Htm
    rw [if_neg h0]
    ihave #HQm := hQ
    imod HQm $$ %mm.1 %k %(hk h0) HQ with HQ
    ihave #HLm := srvLockQ_hQ (GF := GF) π.q
    imod HLm $$ %mm.1 %k %(hk h0) HL with HL
    imodintro
    iframe HIr HL HQ
    iexists S'
    iframe Hk Hck
    isplitr; · ipureintro; exact hm
    have hma : metaAfterSave mm k tm = (k, tm) := by
      unfold metaAfterSave; rw [if_neg h0, if_neg Htm]
    unfold metaRkOk
    rw [hma, hr]
    isplitr
    · iright; iexact Hpair
    by_cases hrt : rtm = W64 0
    · have hra : rtAfterSave r k rtm = r := by unfold rtAfterSave; rw [if_pos (Or.inr hrt)]
      rw [hra]
      obtain ⟨hk1, hmk⟩ := hb h0 hrt
      try iunfold metaRkOk at Hr
      icases Hr with ⟨-, (%Hr1 | ⟨%rt', %Hr2, #Hs1⟩)⟩
      · ileft; ipureintro; exact ⟨hk1, Hr1.2⟩
      · iright; iexists rt'; iframe Hs1; ipureintro
        rw [← hmk]; exact Hr2
    · have hra : rtAfterSave r k rtm = some (k, rtm) := by
        unfold rtAfterSave; rw [if_neg (fun h => h.elim h0 hrt)]
      rw [hra]
      iunfold rsP at Hrs
      icases Hrs with (%H | #Hs)
      · exact absurd H hrt
      iright
      iexists rtm
      iframe Hs
      ipureintro; exact ⟨rfl, hrt⟩

/-- A run of the hook from `st0`: the batch lock held at `st` with the client's half of the
hook's own keys, the meta keys `m`, (keepfix (c)) the raft-term key `r`, the tokens of the keys put so far. -/
def hookTM (γ : BNames) (P : BParams) (b : Loc) (st0 : BSess) (γi γt γr : GName) (m : MetaCI)
    (r : Option (w64 × w64)) : IProp GF :=
  iprop(∃ (st : BSess) (ui ut ur : Bool), batchLocked γ P b st ∗ hkOwn γ (hkData P st.S) ∗
    (if ui then token γi else iprop(True)) ∗ (if ut then token γt else iprop(True)) ∗
    (if ur then token γr else iprop(True)) ∗
    ⌜metaIs st.S m ∧ metaRaftTermOf st.S = r ∧
      -- (claim tie step 4) the hook puts no claim key
      dget st.S schema.metaName schema.leasePrimaryClaimKeyBytes =
        dget st0.S schema.metaName schema.leasePrimaryClaimKeyBytes ∧
      hookRun P st0 st ui ut ur ∧
      (m.1 = W64 0 → m.2 = W64 0 → r = none → st.S = st0.S)⌝)

end defs

/-! ## The batch transaction's meta-keys contract, of the real backend -/

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

theorem hkPut_hk {γ : BNames} {P : BParams} {n k : GoString} {S : Data} (h : P.hk n k = true)
    (ho : P.ok n k = false) :
    hkPut (GF := GF) γ P n k S = hkOwn γ (hkData P S) := by
  unfold hkPut hkPutH; simp only [ho, h, Bool.false_eq_true, ↓reduceIte]

/-- The batch transaction's put of the index, in a run of the hook (its token spent). -/
theorem hookTM_put_ci (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc) (st0 : BSess) (γi γt γr : GName)
    (r : Option (w64 × w64)) (hP : ciKeys P) (hpre : hookPre P st0) (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pb ∗ bF go!"batchTx" b ↦□ t ⊢
      metaPutSpec (btIface t) schema.ciKeyBytes (fun m x => (x, m.2))
        (fun m => hookTM γ P b st0 γi γt γr m r) (token γi) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Ht⟩
  unfold metaPutSpec
  iintro %bk %key %val %m %x %Φ !> ⟨#HM, #Hkey, Hval, HTM, HPT, %Hx⟩ HΦ
  icases isBackend_b γ P W Pk b Pb $$ Hb with ⟨%t', %rt, %db, %lg, -, -, -, -, -, -, -, -, -, -, -,
    %HPw⟩
  dsimp only
  unfold hookTM
  icases HTM with ⟨%st, %ui, %ut, %ur, Hl, Hhk, Hti, Htt, Htr, %Hm⟩
  obtain ⟨hm, hrt, hcl, hr, hz⟩ := Hm
  cases ui
  rotate_left
  · simp only [↓reduceIte]
    iexfalso
    iapply token_exclusive $$ Hti HPT
  simp only [Bool.false_eq_true, ↓reduceIte]
  ihave #Hbk := mvcc.meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  imod ownSlice_persist $$ Hval with #Hval
  have hpend : sint.Z st.pend + 1 < 2 ^ 58 := by
    have h1 := hr.2.2.2.2.2.1
    have h2 := hpre.2.1
    have h3 := hP.2.2.1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    revert h1
    split <;> split <;> intro h1 <;> omega
  have hSB : P.SB mvcc.metaBI.name = true → (∀ kc vc,
      (bktOf st.C mvcc.metaBI.name).lookup kc = some vc → strLt kc schema.ciKeyBytes) ∧
      st.dl.lookup (mvcc.metaBI.name, schema.ciKeyBytes) = none ∧ P.KV schema.ciKeyBytes := by
    intro h
    have := HPw.2.2.2.2 _ h
    rw [show mvcc.metaBI.name = schema.metaName from rfl, hP.2.1] at this
    cases this
  have hhk : P.hk mvcc.metaBI.name schema.ciKeyBytes = true := ciKeys_hk hP (Or.inl rfl)
  have hhk' : P.hk schema.metaName schema.ciKeyBytes = true := ciKeys_hk hP (Or.inl rfl)
  have hok' : P.ok schema.metaName schema.ciKeyBytes = false := BParams.ok_of_not_okKey (by decide)
  wp_apply (hPut γ P W Pk Pb b t st bk mvcc.metaBI key val schema.ciKeyBytes (u64Be x) hP.1
      (by decide) (by decide) hpend hSB (fun h => absurd h (by decide))
      (fun _ => hP.2.2.2.2.2.2.2 _ _ ⟨fun _ => ⟨x, Hx, rfl⟩, fun h => absurd h (by decide)⟩)
      (fun _ _ => by rw [hr.2.2.2.2.2.2.2.2.1.1]; exact hpre.1) false false)
    $$ [$Hb $Ht $Hl $Hbk $Hkey $Hval Hhk] as ⟨-, Hl, Hhk, -, -⟩
  · iframe #
    rw [fkPut_eq γ _ _ (by decide)]
    rw [hkPut_hk hhk (BParams.ok_of_not_okKey (by decide))]
    iframe Hhk
    simp only [rbPut, show mvcc.metaBI.name = schema.metaName from rfl, hP.2.2.2.2.2.2.1,
      Bool.false_eq_true, ↓reduceIte]
    repeat (first | itrivial | isplitr)
  iapply HΦ
  simp only [hkPut, hkPutH, hok', hhk', Bool.false_eq_true, ↓reduceIte]
  iexists (st.put mvcc.metaBI schema.ciKeyBytes (u64Be x) false), true, ut, ur
  rw [show (st.put mvcc.metaBI schema.ciKeyBytes (u64Be x) false).S =
    st.S.insert schema.metaName ((bktOf st.S schema.metaName).insert schema.ciKeyBytes (u64Be x))
    from rfl]
  simp only [eq_self_iff_true, ↓reduceIte]
  iframe Hl Hhk HPT Htt Htr
  ipureintro
  refine ⟨metaIs_put_ci hm Hx, by rw [metaRaftTermOf_put_other ci_ne_rt]; exact hrt,
    by rw [dget_put, if_neg (fun h' => absurd h'.2 (by decide))]; exact hcl, ?_, fun h _ _ => False.elim (Hx h)⟩
  have := hookRun_put (vb := u64Be x) HPw hP hr hpend (Or.inl ⟨rfl, rfl⟩)
  simpa [ci_ne_term, ci_ne_rt] using this

/-- The batch transaction's put of the term, in a run of the hook (its token spent). -/
theorem hookTM_put_term (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc) (st0 : BSess) (γi γt γr : GName)
    (r : Option (w64 × w64)) (hP : ciKeys P) (hpre : hookPre P st0) (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pb ∗ bF go!"batchTx" b ↦□ t ⊢
      metaPutSpec (btIface t) schema.termKeyBytes (fun m x => (m.1, x))
        (fun m => hookTM γ P b st0 γi γt γr m r) (token γt) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Ht⟩
  unfold metaPutSpec
  iintro %bk %key %val %m %x %Φ !> ⟨#HM, #Hkey, Hval, HTM, HPT, %Hx⟩ HΦ
  icases isBackend_b γ P W Pk b Pb $$ Hb with ⟨%t', %rt, %db, %lg, -, -, -, -, -, -, -, -, -, -, -,
    %HPw⟩
  dsimp only
  unfold hookTM
  icases HTM with ⟨%st, %ui, %ut, %ur, Hl, Hhk, Hti, Htt, Htr, %Hm⟩
  obtain ⟨hm, hrt, hcl, hr, hz⟩ := Hm
  cases ut
  rotate_left
  · simp only [↓reduceIte]
    iexfalso
    iapply token_exclusive $$ Htt HPT
  simp only [Bool.false_eq_true, ↓reduceIte]
  ihave #Hbk := mvcc.meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  imod ownSlice_persist $$ Hval with #Hval
  have hpend : sint.Z st.pend + 1 < 2 ^ 58 := by
    have h1 := hr.2.2.2.2.2.1
    have h2 := hpre.2.1
    have h3 := hP.2.2.1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    revert h1
    split <;> split <;> intro h1 <;> omega
  have hSB : P.SB mvcc.metaBI.name = true → (∀ kc vc,
      (bktOf st.C mvcc.metaBI.name).lookup kc = some vc → strLt kc schema.termKeyBytes) ∧
      st.dl.lookup (mvcc.metaBI.name, schema.termKeyBytes) = none ∧ P.KV schema.termKeyBytes := by
    intro h
    have := HPw.2.2.2.2 _ h
    rw [show mvcc.metaBI.name = schema.metaName from rfl, hP.2.1] at this
    cases this
  have hhk : P.hk mvcc.metaBI.name schema.termKeyBytes = true := ciKeys_hk hP (Or.inr rfl)
  have hhk' : P.hk schema.metaName schema.termKeyBytes = true := ciKeys_hk hP (Or.inr rfl)
  have hok' : P.ok schema.metaName schema.termKeyBytes = false := BParams.ok_of_not_okKey (by decide)
  wp_apply (hPut γ P W Pk Pb b t st bk mvcc.metaBI key val schema.termKeyBytes (u64Be x) hP.1
      (by decide) (by decide) hpend hSB (fun h => absurd h (by decide))
      (fun _ => hP.2.2.2.2.2.2.2 _ _ ⟨fun _ => ⟨x, Hx, rfl⟩, fun h => absurd h (by decide)⟩)
      (fun _ _ => by rw [hr.2.2.2.2.2.2.2.2.1.1]; exact hpre.1) false false)
    $$ [$Hb $Ht $Hl $Hbk $Hkey $Hval Hhk] as ⟨-, Hl, Hhk, -, -⟩
  · iframe #
    rw [fkPut_eq γ _ _ (by decide)]
    rw [hkPut_hk hhk (BParams.ok_of_not_okKey (by decide))]
    iframe Hhk
    simp only [rbPut, show mvcc.metaBI.name = schema.metaName from rfl, hP.2.2.2.2.2.2.1,
      Bool.false_eq_true, ↓reduceIte]
    repeat (first | itrivial | isplitr)
  iapply HΦ
  simp only [hkPut, hkPutH, hok', hhk', Bool.false_eq_true, ↓reduceIte]
  iexists (st.put mvcc.metaBI schema.termKeyBytes (u64Be x) false), ui, true, ur
  rw [show (st.put mvcc.metaBI schema.termKeyBytes (u64Be x) false).S =
    st.S.insert schema.metaName ((bktOf st.S schema.metaName).insert schema.termKeyBytes (u64Be x))
    from rfl]
  simp only [eq_self_iff_true, ↓reduceIte]
  iframe Hl Hhk HPT Hti Htr
  ipureintro
  refine ⟨metaIs_put_term hm Hx, by rw [metaRaftTermOf_put_other term_ne_rt]; exact hrt,
    by rw [dget_put, if_neg (fun h' => absurd h'.2 (by decide))]; exact hcl, ?_, fun _ h _ => False.elim (Hx h)⟩
  have := hookRun_put (vb := u64Be x) HPw hP hr hpend (Or.inr (Or.inl ⟨rfl, rfl⟩))
  simpa [ci_ne_term.symm, term_ne_rt] using this

/-- The values a read of a meta key holding `x` returns, readable as `Rd` says. -/
def metaRdVals (Rd : GoSlice → GoString → IProp GF) (vs : GoSlice) (x : w64) : IProp GF :=
  if x = W64 0 then iprop(vs ↦*□ ([] : List GoSlice))
  else iprop(∃ s : GoSlice, vs ↦*□ [s] ∗ □ Rd s (u64Be x))

theorem keyVals_enc {Rd : GoSlice → GoString → IProp GF} {ks vs : GoSlice} {B : BktData}
    {k : GoString} {x : w64} (h : B.lookup k = encMeta x) :
    mvcc.keyVals Rd ks vs B k ⊢ metaRdVals Rd vs x := by
  unfold mvcc.keyVals metaRdVals
  unfold encMeta at h
  by_cases hx : x = W64 0
  · rw [if_pos hx] at h
    rw [if_pos hx]
    simp only [h]
    iintro ⟨-, #H⟩
    iexact H
  · rw [if_neg hx] at h
    rw [if_neg hx]
    simp only [h]
    iintro ⟨%ksl, %vsl, -, -, #Hv, #Hr⟩
    iexists vsl
    iframe Hv Hr

/-- The batch transaction's read of a meta key, in a run of the hook: the writer's contents,
the value readable while the run's resource is held (bbolt's slices, valid while the lock is
held in the same transaction). -/
theorem hookTM_range (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc) (st0 : BSess) (γi γt γr : GName)
    (r : Option (w64 × w64)) (kn : GoString) (sel : MetaCI → w64)
    (hsel : ∀ (S : Data) (m : MetaCI), metaIs S m → dget S schema.metaName kn = encMeta (sel m)) (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pb ∗ bF go!"batchTx" b ↦□ t ⊢
      metaRangeSpec (btIface t) kn sel ⊤ (fun m => hookTM γ P b st0 γi γt γr m r)
        (fun m => hookTM γ P b st0 γi γt γr m r) iprop(True) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Ht⟩
  unfold metaRangeSpec
  iintro %bk %key %Φ #HM #Hkey - HAU
  unfold readAU
  imod HAU with ⟨%m, HTM, Hclose⟩
  dsimp only
  unfold hookTM
  icases HTM with ⟨%st, %ui, %ut, %ur, Hl, Hhk, Hti, Htt, Htr, %Hm⟩
  obtain ⟨hm, hrt, hcl, hr, hz⟩ := Hm
  ihave #Hbk := mvcc.meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iapply wp_fupd
  wp_apply (hUR γ P W Pk Pb b t st bk mvcc.metaBI key slice.nil kn [] DFrac.discard DFrac.discard
      (W64 0) (by simp))
    $$ [$Hb $Ht $Hl $Hbk $Hkey $Hnil] as %ks %vs ⟨Hl, -, -, Hout, #Hcap⟩
  irevert Hout
  rw [cursorRange_single _ _ _ (bktEnts_sorted _), lastVal_bktEnts]
  iintro Hout
  imod mvcc.kvsOutRd_keyVals _ st.tx ks vs _ kn $$ Hout with #Hkv
  have hv : (bktOf st.S schema.metaName).lookup kn = encMeta (sel m) := by
    rw [← dget_eq_bktOf]; exact hsel st.S m hm
  ihave #Hkv2 := keyVals_enc hv $$ Hkv
  imod Hclose $$ [Hl Hhk Hti Htt Htr] with HΨ
  · iexists st, ui, ut, ur
    iframe
    ipureintro; exact ⟨hm, hrt, hcl, hr, hz⟩
  imodintro
  iapply HΨ
  isplitr
  rotate_left
  · itrivial
  unfold metaValsA metaRdVals
  by_cases h0 : sel m = W64 0
  · simp only [h0, ↓reduceIte]
    iexact Hkv2
  · simp only [h0, ↓reduceIte]
    icases Hkv2 with ⟨%vsl, #Hvs, #Hrd⟩
    iexists vsl
    iframe Hvs
    iintro !> ⟨HTM, -⟩
    icases HTM with ⟨%st', %ui', %ut', %ur', Hl', Hhk', Hti', Htt', Htr', %Hm'⟩
    have htx : st'.tx = st.tx ∧ st'.nm = st.nm :=
      ⟨by rw [Hm'.2.2.2.1.2.2.2.2.2.2.2.1.1, hr.2.2.2.2.2.2.2.1.1], by rw [Hm'.2.2.2.1.2.2.2.2.2.2.2.1.2, hr.2.2.2.2.2.2.2.1.2]⟩
    ihave Hc := Hcap $$ %vsl %(u64Be (sel m)) %st' Hrd Hl'
    ihave Hc2 := Hc $$ []
    · ipureintro; exact htx
    icases Hc2 with ⟨%dq', Hsl, Hcl⟩
    iexists dq'
    iframe Hsl
    iintro Hsl
    ihave Hl' := Hcl $$ Hsl
    isplitl
    · iexists st', ui', ut', ur'
      iframe
      ipureintro; exact Hm'
    · itrivial

/-- The batch transaction in a run of the hook is a `metaWriter` of the run's resource. -/
theorem hookTM_writer (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc) (st0 : BSess) (γi γt γr : GName)
    (r : Option (w64 × w64)) (hP : ciKeys P) (hpre : hookPre P st0) (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pb ∗ bF go!"batchTx" b ↦□ t ⊢
      metaWriter (btIface t) (fun m => hookTM γ P b st0 γi γt γr m r) (token γi) (token γt) := by
  iintro #H
  unfold metaWriter metaReader
  isplitr
  · isplitr
    · iintro !>
      iapply hookTM_range hUR hID hName hSafe γ P W Pk b t st0 γi γt γr r schema.ciKeyBytes Prod.fst
        (fun _ _ h => h.1) (Pb := Pb) $$ H
    · iintro !>
      iapply hookTM_range hUR hID hName hSafe γ P W Pk b t st0 γi γt γr r schema.termKeyBytes Prod.snd
        (fun _ _ h => h.2) (Pb := Pb) $$ H
  isplitr
  · iintro !>
    iapply hookTM_put_ci hPut hID hName hSafe γ P W Pk b t st0 γi γt γr r hP hpre (Pb := Pb) $$ H
  · iintro !>
    iapply hookTM_put_term hPut hID hName hSafe γ P W Pk b t st0 γi γt γr r hP hpre (Pb := Pb) $$ H

/-- (keepfix (c)) The batch transaction's put of the raft-term key, in a run of the hook (its token spent): the
transaction is a `metaRtWriter` of the run's resource. -/
theorem hookTM_rtWriter (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc) (st0 : BSess) (γi γt γr : GName)
    (hP : ciKeys P) (hpre : hookPre P st0) (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pb ∗ bF go!"batchTx" b ↦□ t ⊢
      metaRtWriter (btIface t) (hookTM γ P b st0 γi γt γr) (token γr) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Ht⟩
  unfold metaRtWriter
  iintro !> %bk %key %val %m %r %k %rt %Φ !> ⟨#HM, #Hkey, Hval, HTM, HPT, %Hx⟩ HΦ
  icases isBackend_b γ P W Pk b Pb $$ Hb with ⟨%t', %rt', %db, %lg, -, -, -, -, -, -, -, -, -, -, -,
    %HPw⟩
  unfold hookTM
  icases HTM with ⟨%st, %ui, %ut, %ur, Hl, Hhk, Hti, Htt, Htr, %Hm⟩
  obtain ⟨hm, hrt, hcl, hr, hz⟩ := Hm
  cases ur
  rotate_left
  · simp only [↓reduceIte]
    iexfalso
    iapply token_exclusive $$ Htr HPT
  simp only [Bool.false_eq_true, ↓reduceIte]
  ihave #Hbk := mvcc.meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  imod ownSlice_persist $$ Hval with #Hval
  have hpend : sint.Z st.pend + 1 < 2 ^ 58 := by
    have h1 := hr.2.2.2.2.2.1
    have h2 := hpre.2.1
    have h3 := hP.2.2.1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    revert h1
    split <;> split <;> intro h1 <;> omega
  have hSB : P.SB mvcc.metaBI.name = true → (∀ kc vc,
      (bktOf st.C mvcc.metaBI.name).lookup kc = some vc → strLt kc schema.raftTermKeyBytes) ∧
      st.dl.lookup (mvcc.metaBI.name, schema.raftTermKeyBytes) = none ∧ P.KV schema.raftTermKeyBytes := by
    intro h
    have := HPw.2.2.2.2 _ h
    rw [show mvcc.metaBI.name = schema.metaName from rfl, hP.2.1] at this
    cases this
  have hhk : P.hk mvcc.metaBI.name schema.raftTermKeyBytes = true := ciKeys_hk_rt hP
  have hhk' : P.hk schema.metaName schema.raftTermKeyBytes = true := ciKeys_hk_rt hP
  have hok' : P.ok schema.metaName schema.raftTermKeyBytes = false := BParams.ok_of_not_okKey (by decide)
  wp_apply (hPut γ P W Pk Pb b t st bk mvcc.metaBI key val schema.raftTermKeyBytes (u64Be k ++ u64Be rt) hP.1
      (by decide) (by decide) hpend hSB (fun h => absurd h (by decide))
      (fun _ => hP.2.2.2.2.2.2.2 _ _ ⟨fun h => h.elim (fun h => (ci_ne_rt h.symm).elim)
        (fun h => (term_ne_rt h.symm).elim), fun h => absurd h (by decide)⟩)
      (fun _ _ => by rw [hr.2.2.2.2.2.2.2.2.1.1]; exact hpre.1) false false)
    $$ [$Hb $Ht $Hl $Hbk $Hkey $Hval Hhk] as ⟨-, Hl, Hhk, -, -⟩
  · iframe #
    rw [fkPut_eq γ _ _ (by decide)]
    rw [hkPut_hk hhk (BParams.ok_of_not_okKey (by decide))]
    iframe Hhk
    simp only [rbPut, show mvcc.metaBI.name = schema.metaName from rfl, hP.2.2.2.2.2.2.1,
      Bool.false_eq_true, ↓reduceIte]
    repeat (first | itrivial | isplitr)
  iapply HΦ
  simp only [hkPut, hkPutH, hok', hhk', Bool.false_eq_true, ↓reduceIte]
  iexists (st.put mvcc.metaBI schema.raftTermKeyBytes (u64Be k ++ u64Be rt) false), ui, ut, true
  rw [show (st.put mvcc.metaBI schema.raftTermKeyBytes (u64Be k ++ u64Be rt) false).S =
    st.S.insert schema.metaName ((bktOf st.S schema.metaName).insert schema.raftTermKeyBytes
      (u64Be k ++ u64Be rt)) from rfl]
  simp only [eq_self_iff_true, ↓reduceIte]
  iframe Hl Hhk HPT Hti Htt
  ipureintro
  refine ⟨metaIs_put_rt hm, metaRaftTermOf_put_rt k rt,
    by rw [dget_put, if_neg (fun h' => absurd h'.2 (by decide))]; exact hcl, ?_, fun _ _ h => by cases h⟩
  have := hookRun_put (vb := u64Be k ++ u64Be rt) HPw hP hr hpend (Or.inr (Or.inr ⟨rfl, rfl⟩))
  simpa [ci_ne_rt.symm, term_ne_rt.symm] using this

end proofs

/-! ## The pre-commit hook: the consistent index's `UnsafeSave` over the real backend -/

section texan
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A Texan triple from its form without the later on the continuation, for an expression that
takes a step (the continuation is framed over it). -/
theorem texan_of_strong (e : Expr) (C P Q : IProp GF) (v : val) [Persistent C]
    (he : Iris.ProgramLogic.ToVal.toVal e = none)
    (h : C ⊢ ∀ Φ, P -∗ (Q -∗ Φ v) -∗ WP e {{ Φ }}) :
    C ⊢ □ ∀ Φ, P -∗ ▷ (Q -∗ Φ v) -∗ WP e {{ Φ }} := by
  iintro #HC !> %Φ HP HΦ
  iapply (wp_wand (Φ := fun w => iprop((Q -∗ Φ v) ∗ (⌜w = v⌝ ∗ Q)))) $$ [HP HΦ]
  · iapply (wp_frame_step_l' he Std.LawfulSet.subset_refl)
    iframe HΦ
    iapply h $$ HC HP
    iintro HQ
    iframe HQ
    ipureintro; rfl
  · iintro %w ⟨HΦ, %Hw, HQ⟩
    subst Hw
    iapply HΦ $$ HQ

end texan

section hook
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
variable [cindex_sem : go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]
/- (T10 session 10) Generic over the apply protocol's image row `Rw` (`consInv γA Rw`). -/
variable {Rw : TRow GF}

-- (keepfix (c)) The server's cluster: the consistent index keeps the pair predicate `srvCIP cl γA.reg γA.dn` (S4-A), and the
-- batch lock's resource is `metaTMR cl`; the hooks take `srvTermPos cl` (a committed entry's term is not 0).
variable (cl : Cluster)

/-- (bootstrap restart S4-A, 2026-12-02) **What a registered hook's save takes of the pair predicate**:
the index `k` its commit read (`commit_save_au`: not below the mirror `mm.1`, itself not below the opened
index, `hge`), with `srvCIP`, is a committed pair, and if saved at raft term 0 it is the hook's backend's
opened index and stored index (`regd_bootIdx`), what `metaTMR_after_save` needs. -/
theorem hook_pairP (γA : ApplyNames) (mm : MetaCI) (k tm rtm : w64)
    (hge : uint.Z γA.m0.1 ≤ uint.Z mm.1) (hmono : k ≠ W64 0 → uint.Z mm.1 ≤ uint.Z k) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γA Rw Lk) ⊢ applyRegd γA -∗
      ghostVar γA.mt (1 : Qp).half (if k = W64 0 then mm.1 else k) -∗
      (⌜k = W64 0⌝ ∨ □ srvCIP cl γA.reg γA.dn k tm rtm) ={⊤}=∗
      ghostVar γA.mt (1 : Qp).half (if k = W64 0 then mm.1 else k) ∗
      (⌜k = W64 0⌝ ∨ □ srvCIPair cl k tm) ∗
      ⌜k ≠ W64 0 → rtm = W64 0 → k = γA.ph.m0.1 ∧ mm.1 = k⌝ := by
  iintro #Hinv #Hreg Hmt #HP
  icases HP with (%h0 | #HP)
  · imodintro
    iframe Hmt
    isplitr
    · ileft; ipureintro; exact h0
    ipureintro; intro h; exact absurd h0 h
  iunfold srvCIP at HP
  icases HP with ⟨#Hpair, (%Hrt | #Hbi)⟩
  · imodintro
    iframe Hmt
    isplitr
    · iright; iexact Hpair
    ipureintro; intro _ h; exact absurd h Hrt
  imod regd_bootIdx (Lk := Lk) γA _ k $$ Hinv Hreg Hmt Hbi with ⟨Hmt, %Hle⟩
  imodintro
  iframe Hmt
  isplitr
  · iright; iexact Hpair
  ipureintro
  intro hk _
  have h1 := hmono hk
  simp only [ApplyNames.m0] at Hle hge
  refine ⟨?_, ?_⟩ <;> word


/-- I-F, I-L. The boot hook leaves the whole writer contents untouched at zero.
Every actual put witnesses a nonzero component of the indexer's result. -/
theorem hookTM_saveAtZero (st st' : BSess) (mm : MetaCI) (k tm rtm : w64)
    (Hmm : metaIs st.S mm) (h1 : metaIs st'.S (metaAfterSave mm k tm))
    (hz : (metaAfterSave mm k tm).1 = W64 0 → (metaAfterSave mm k tm).2 = W64 0 →
      rtAfterSave (metaRaftTermOf st.S) k rtm = none → st'.S = st.S) :
    storage.saveAtZero st st' := by
  intro hidx ht hrt
  have hi : (metaAfterSave mm k tm).1 = W64 0 := by
    rw [h1.1] at hidx
    apply Classical.byContradiction; intro hn
    simp only [encMeta, ite_eq_right hn, reduceCtorEq] at hidx
  have hk : k = W64 0 := by
    apply Classical.byContradiction; intro hn
    rw [metaAfterSave_fst, ite_eq_right hn] at hi
    exact hn hi
  apply hz hi
  · rw [Hmm.2] at ht
    unfold metaAfterSave
    rw [ite_eq_left hk]
    apply Classical.byContradiction; intro hn
    simp only [encMeta, ite_eq_right hn, reduceCtorEq] at ht
  · simp [rtAfterSave, hk, metaRaftTermOf, hrt]

/-- **The consistent index's pre-commit hook over the real backend**, with the run's facts
(`hookRun`: what the server's hook needs for its `confState` put): `ci.UnsafeSave(t)`, by the
holder of the batch lock in the hook's window, with the server's batch-lock resource
(`batchLockInv`: the stored index's mirror, the meta keys as the client's half of the hook's own
keys, the lock's token), is a hook step that gives the resource back: the meta keys now hold
what the commit persists, the consistent index read at the commit (`commit_save_au`: no entry
above it has writes in the buffer, every entry at or below it has been processed). (I-L step 5b, ledger 2026-12-12)
With the batch lock's view-indexed resource `Pr` lent (and returned: the run keeps `rbData`), the save runs
`commit_save_auL` with the lock's certificate wand (`lkCertW`), and returns the certificate `□ Hk st'.S` of the data it
leaves through `hHk`: the commit's certificate `Hc` of the view at the stored index, or the backend is retired. -/
theorem ci_hook_backend_runC (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (st : BSess) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF) (Hk : Data → IProp GF)
    (hHk : ∀ (S : Data) (m : MetaCI), metaIs S m →
      (iprop(□ (Hc (rbData P S) m.1 ∨ applyRetired γA)) : IProp GF) ⊢ □ Hk S) (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      □ (∀ (v : GMap GoString BktData) (m : w64), ⌜m ≠ W64 0⌝ -∗
        □ (Hc v m ∨ applyRetired γA) -∗ isBackend γ P W Pk b Pb) ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (srvCIP cl γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      applyRegd γA ∗ lkCertW γA Lk Pr Hc ⊢
      {{ batchLocked γ P b st ∗ batchLockInv γA (metaTMR cl γA.ph γ P Ir Q) ∗ Pr (rbData P st.S) ∗ ⌜hookPre P st⌝ }}
        (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeSave"))
          (Val #(interface.mkOk (go.GoType.PointerType batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ (st' : BSess) (ui ut ur : Bool), batchLocked γ P b st' ∗
          batchLockInv γA (metaTMR cl γA.ph γ P Ir Q) ∗ Pr (rbData P st'.S) ∗ □ Hk st'.S ∗
          ⌜hookRun P st st' ui ut ur ∧ storage.saveAtZero st st'⌝ }} := by
  apply texan_of_strong _ _ _ _ _ (by rfl)
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hreg, #Hlc⟩ %Φ ⟨Hl, Hbl, HPr, %Hpre⟩ HΦ
  iunfold batchLockInv at Hbl
  icases Hbl with ⟨%mm, Hmt, HTM, Hpend, #HregF, #Htm⟩
  icases metaTMR_agree (Ir := Ir) (Q := Q) cl γA.ph γ hP b st mm $$ [$Hl $HTM] with ⟨Hl, Hhk, %Hmm, Hck, #Hrk, HIr⟩
  imod token_alloc with ⟨%γi, Hti⟩
  imod token_alloc with ⟨%γt, Htt⟩
  imod token_alloc with ⟨%γr, Htr⟩
  ihave HTM : hookTM γ P b st γi γt γr mm (metaRaftTermOf st.S) $$ [Hl Hhk]
  · unfold hookTM
    iexists st, false, false, false
    iframe Hl Hhk
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitr; · itrivial
    isplitr; · itrivial
    isplitr; · itrivial
    ipureintro; exact ⟨Hmm, by trivial, by trivial, hookRun_refl P st, fun _ _ _ => True.intro⟩
  imod regd_mt_ge (Lk := Lk) γA mm.1 $$ Hinv Hreg Hmt with ⟨Hmt, %Hge⟩
  iapply wp_fupd
  iapply (hSave ci γA.ci (srvCIP cl γA.reg γA.dn) (btIface t) (hookTM γ P b st γi γt γr) (token γi) (token γt)
    (token γr) mm (metaRaftTermOf st.S)) $$
    [HTM Hti Htt Htr] [Hmt Hpend HΦ HIr Hck HPr]
  · iframe Hcpkg Hci HTM Hti Htt Htr
  iunfold lkCertW at Hlc
  iapply (commit_save_auL (Rw := Rw) γA mm _ Lk (fun m => iprop(Pr (rbData P st.S) ∗ □ Hc (rbData P st.S) m))
    (Pr (rbData P st.S))) $$ Hinv Hmt Hpend Hreg HPr [Hlc]
  · iintro HX; iapply Hlc $$ %(rbData P st.S) HX
  iintro %k %s %Hmono %Hok Hmt Hpend - #Hkd HRc
  ihave ⟨HPr, #HHc⟩ : iprop(Pr (rbData P st.S) ∗
      □ (Hc (rbData P st.S) (if k = W64 0 then mm.1 else k) ∨ applyRetired γA)) $$ [HRc]
  · icases HRc with (⟨HPr, #HHc⟩ | ⟨HPr, #HHr⟩)
    · iframe HPr; imodintro; ileft; iexact HHc
    · iframe HPr; imodintro; iright; iexact HHr
  isplitr
  · ipureintro; exact Hmono
  isplitr
  · iintro !> %hne
    ihave #Hact := Hb $$ %(rbData P st.S) %k %hne []
    · isimp only [ite_eq_right hne] at HHc
      iexact HHc
    ihave #Hw := hookTM_writer hPut hUR hID hName hSafe γ P W Pk b t st γi γt γr (metaRaftTermOf st.S) hP
      Hpre (Pb := Pb) $$ [$Hpkg $Hsch $Hact $Ht]
    ihave #Hwr := hookTM_rtWriter hPut hID hName hSafe γ P W Pk b t st γi γt γr hP Hpre (Pb := Pb) $$
      [$Hpkg $Hsch $Hact $Ht]
    iframe Hw Hwr
  iintro %tm %rtm #HP #HrsP HTM
  ihave %hrs := applyRegdF_rs γA $$ HregF
  ihave #HrsP : rsP (GF := GF) γA.ph.rs rtm $$ [HrsP]
  · rw [hrs]; iexact HrsP
  unfold hookTM
  icases HTM with ⟨%st', %ui, %ut, %ur, Hl, Hhk, -, -, -, %Hm'⟩
  have hrb : rbData P st'.S = rbData P st.S := Hm'.2.2.2.1.2.2.2.1
  ihave #HHk : iprop(□ Hk st'.S) $$ [HHc]
  · iapply (hHk st'.S (metaAfterSave mm k tm) Hm'.1)
    rw [metaAfterSave_fst, hrb]; iexact HHc
  ihave HPr : Pr (rbData P st'.S) $$ [HPr]
  · rw [hrb]; iexact HPr
  imod (hook_pairP (Lk := Lk) cl γA mm k tm rtm Hge Hmono) $$ Hinv Hreg Hmt HP with ⟨Hmt, #HP', %Hb⟩
  ihave Hck : metaCk (GF := GF) γA.ph P st'.S $$ [Hck]
  · unfold metaCk; rw [claimOfP_congr Hm'.2.2.1]; iexact Hck
  imod (metaTMR_after_save (Ir := Ir) (Q := Q) (hQ := hQ) cl γA.ph γ P mm k tm rtm st'.S (metaRaftTermOf st.S) Hm'.1
      Hm'.2.1 Hb Hmono) $$
    Htp Hhk Hck Hrk HP' HrsP HIr with HTMR
  imodintro
  iapply HΦ
  iexists st', ui, ut, ur
  iframe Hl HPr HHk
  isplitl
  · unfold batchLockInv
    iexists (metaAfterSave mm k tm)
    rw [metaAfterSave_fst]
    iframe Hmt Hpend HregF
    isplitl [HTMR]
    · iexact HTMR
    iapply termOk_after_save $$ Htm Hkd
  · ipureintro
    refine ⟨Hm'.2.2.2.1, ?_⟩
    exact hookTM_saveAtZero st st' mm k tm rtm Hmm Hm'.1 Hm'.2.2.2.2

/-- `ci_hook_backend_runC` at the trivial lock resource and certificate. -/
theorem ci_hook_backend_run (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (st : BSess) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isBackend γ P W Pk b ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (srvCIP cl γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      applyRegd γA ⊢
      {{ batchLocked γ P b st ∗ batchLockInv γA (metaTMR cl γA.ph γ P Ir Q) ∗ ⌜hookPre P st⌝ }}
        (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeSave"))
          (Val #(interface.mkOk (go.GoType.PointerType batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ (st' : BSess) (ui ut ur : Bool), batchLocked γ P b st' ∗
          batchLockInv γA (metaTMR cl γA.ph γ P Ir Q) ∗ ⌜hookRun P st st' ui ut ur ∧ storage.saveAtZero st st'⌝ }} := by
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hreg⟩
  ihave #Hlc := lkCertW_true (GF := GF) γA Lk
  iintro !> %Φ ⟨Hl, Hbl, %Hpre⟩ HΦ
  iapply (ci_hook_backend_runC (Rw := Rw) cl hSave hPut hUR hID hName hSafe γA ci γ P W Pk b t hP st Lk Ir Q hQ
      (fun _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ => iprop(True))
      (fun _ _ _ => by iintro -; imodintro; itrivial)) $$ [] [Hl Hbl]
  · iframe Hpkg Hsch Hcpkg Ht Hci Htp Hinv Hreg Hlc
    iintro !> %_ %_ %_ _; iexact Hb
  · iframe Hl Hbl
    repeat (isplitr; · itrivial)
    ipureintro; exact Hpre
  iintro !> ⟨%st', %ui, %ut, %ur, Hl, Hbl, -, -, %Hr⟩
  iapply HΦ
  iexists st', ui, ut, ur
  iframe Hl Hbl
  ipureintro; exact Hr

/-- **The consistent index's pre-commit hook over the real backend**: `ci.UnsafeSave(t)`, by the
holder of the batch lock in the hook's window, with the server's batch-lock resource
(`batchLockInv`: the stored index's mirror, the meta keys as the client's half of the hook's own
keys, the lock's token), is a hook step that gives the resource back: the meta keys now hold
what the commit persists, the consistent index read at the commit (`commit_save_au`: no entry
above it has writes in the buffer, every entry at or below it has been processed). -/
theorem ci_hook_backend (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (st : BSess) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isBackend γ P W Pk b ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (srvCIP cl γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      applyRegd γA ⊢
      {{ batchLocked γ P b st ∗ batchLockInv γA (metaTMR cl γA.ph γ P Ir Q) ∗ ⌜hookPre P st⌝ }}
        (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeSave"))
          (Val #(interface.mkOk (go.GoType.PointerType batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ st' : BSess, batchLocked γ P b st' ∗ batchLockInv γA (metaTMR cl γA.ph γ P Ir Q) ∗
          ⌜hookStep P st st'⌝ }} := by
  iintro #H !> %Φ Hpre HΦ
  iapply (ci_hook_backend_run (Lk := Lk) (Ir := Ir) (Q := Q) (hQ := hQ) cl hSave hPut hUR hID hName hSafe γA ci γ P W Pk b t hP st) $$ H Hpre
  iintro !> ⟨%st', %ui, %ut, %ur, Hl, Hbl, %Hr⟩
  iapply HΦ
  iexists st'
  iframe Hl Hbl
  ipureintro; exact hookStep_of_run hP Hr.1

/-- **What a hook of the backend `γB` with the server's batch-lock resource at `γA` knows of its
names** (persistent; D22 receiver epochs, S8b, 2026-10-24): registered, or carrying `γB`'s
write-back and open names (the batch-lock resource of a backend `applySnapshot` opens). -/
def regdOrLink (γA : ApplyNames) (γB : BNames) : IProp GF :=
  iprop(applyRegd γA ∨ ⌜γB.wb = γA.ph.bwb ∧ γB.opn = γA.ph.bopn⌝)

instance regdOrLink_persistent (γA : ApplyNames) (γB : BNames) :
    Persistent (regdOrLink (GF := GF) γA γB) := by
  unfold regdOrLink; infer_instance

/-- **The batch lock's registration, in a hook** (S8b): with `regdOrLink`, a commit's hook of the
backend `γ` (its batch lock held, its commit paid) finds its names registered: from the lock's
resource, or the premise, or (a future backend's) by `fut_resolve`. -/
theorem batchLockInv_resolve (γA : ApplyNames) (TM : MetaCI → IProp GF) (γ : BNames) (P : BParams)
    (b : Loc) (st : BSess) (stop : Bool) (m u : Nat) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γA Rw Lk) ∗ regdOrLink γA γ ⊢ batchLockInv γA TM -∗ batchLocked γ P b st -∗
      payIn γ st stop m u -∗ |={⊤}=> applyRegd γA ∗ batchLockInv γA TM ∗ batchLocked γ P b st ∗
        payIn γ st stop m u := by
  iintro ⟨#Hinv, #Hrl⟩ Hbl Hl Hpay
  iunfold batchLockInv at Hbl
  icases Hbl with ⟨%mm, Hmt, HTM, Hpend, #HregF, #Htm⟩
  ihave Hbl : batchLockInv γA TM $$ [Hmt HTM Hpend]
  · iunfold batchLockInv; iexists mm; iframe Hmt HTM Hpend HregF Htm
  iunfold applyRegdF at HregF
  icases HregF with ⟨(#Hreg | #Hfut), -⟩
  · imodintro; iframe Hreg Hbl Hl Hpay
  iunfold regdOrLink at Hrl
  icases Hrl with (#Hreg | %Hlink)
  · imodintro; iframe Hreg Hbl Hl Hpay
  imod fut_resolve (Lk := Lk) γA γ P b st stop m u Hlink.1 Hlink.2 $$ Hinv Hfut Hl Hpay with ⟨#Hreg, Hl, Hpay⟩
  imodintro; iframe Hreg Hbl Hl Hpay

/-- The `hookFnSpec` of a hook function that runs the consistent index's `UnsafeSave` on the
batch transaction (etcd's `BackendHooks.OnPreCommitUnsafe` does that first; its `confState` part,
and the struct, are not translated: `storage/hooks.go`), the server's batch-lock resource as the
hooks' resource. -/
theorem ci_hookFnSpec (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (f : GoFunc) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isBackend γ P W Pk b ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (srvCIP cl γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      regdOrLink γA γ ∗
      □ (∀ (v : val) (Ψ : val → IProp GF),
          WP (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeSave"))
            (Val v)) {{ Ψ }} -∗
          WP (App (Val #f) (Val v)) {{ Ψ }}) ⊢
      hookFnSpec γ P (batchLockInv γA (metaTMR cl γA.ph γ P Ir Q)) b t f := by
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hrl, #Hf⟩
  unfold hookFnSpec
  iintro !> %st %stop %m %u %Φ !> ⟨Hl, Hbl, %Hpre, Hpay⟩ HΦ
  imod batchLockInv_resolve (Lk := Lk) γA (metaTMR cl γA.ph γ P Ir Q) γ P b st stop m u $$ [$Hinv $Hrl] Hbl Hl Hpay
    with ⟨#Hreg, Hbl, Hl, Hpay⟩
  iapply Hf
  iapply (ci_hook_backend (Lk := Lk) (Ir := Ir) (Q := Q) (hQ := hQ) (Rw := Rw) cl hSave hPut hUR hID hName hSafe γA ci γ P W Pk b t hP st) $$
    [] [Hl Hbl]
  · iframe #
  · iframe Hl Hbl; ipureintro; exact Hpre
  iintro !> ⟨%st', Hl, Hbl, %Hs⟩
  iapply HΦ
  iexists st'
  iframe Hl Hbl Hpay
  ipureintro; exact Hs

/-- A run of the consistent index's hook leaves what the server's hook's `confState` put needs
(`storage.hookSaveStep`): a third put's room (`hookMax ≥ 3`). -/
theorem hookSaveStep_of_run {P : BParams} (hH : storage.hooksParams P) {st0 st : BSess}
    {ui ut ur : Bool} (h : hookRun P st0 st ui ut ur ∧ storage.saveAtZero st0 st) :
    storage.hookSaveStep P st0 st := by
  obtain ⟨hC, hR, hS, hB, hW, hp, hn, htx, hc, -, -⟩ := h.1
  have h3 := hH.2.2.2.1
  refine ⟨hC, hR, hS, hB, hW, ?_, ?_, by rw [hn]; exact Int.le_refl _, htx.1, hc, h.2⟩
  · rw [hp]; split <;> split <;> split <;> omega
  · rw [hp]; split <;> split <;> split <;> omega

/-- **The consistent index's save is the server's hook's indexer save** (`storage.saveSpec`):
over the real backend, the server's batch-lock resource the hooks' resource, for parameters
whose hook's own keys are the consistent index's (`ciKeys`) and that let the hook save the
`confState` (`hooksParams`). (I-L step 5b) With the lock's `Pr` lent and the certificate `Hk`
(`ci_hook_backend_runC`). -/
theorem ci_saveSpecCG (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (hH : storage.hooksParams P) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF) (Hk : Data → IProp GF)
    (hHk : ∀ (S : Data) (m : MetaCI), metaIs S m →
      (iprop(□ (Hc (rbData P S) m.1 ∨ applyRetired γA)) : IProp GF) ⊢ □ Hk S) (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      □ (∀ (v : GMap GoString BktData) (m : w64), ⌜m ≠ W64 0⌝ -∗
        □ (Hc v m ∨ applyRetired γA) -∗ isBackend γ P W Pk b Pb) ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (srvCIP cl γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      regdOrLink γA γ ∗ lkCertW γA Lk Pr Hc ⊢
      storage.saveSpec γ P (batchLockInv γA (metaTMR cl γA.ph γ P Ir Q)) b t
        ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩ Pr Hk := by
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hrl, #Hlc⟩
  unfold storage.saveSpec
  iintro !> %st %stop %m %u %Φ !> ⟨Hl, Hbl, HPr, %Hpre, Hpay⟩ HΦ
  imod batchLockInv_resolve (Lk := Lk) γA (metaTMR cl γA.ph γ P Ir Q) γ P b st stop m u $$ [$Hinv $Hrl] Hbl Hl Hpay
    with ⟨#Hreg, Hbl, Hl, Hpay⟩
  iapply (ci_hook_backend_runC (Rw := Rw) cl hSave hPut hUR hID hName hSafe γA ci γ P W Pk b t hP st Lk Ir Q hQ
      Pr Hc Hk hHk Pb) $$ []
    [Hl Hbl HPr]
  · iframe #
  · iframe Hl Hbl HPr; ipureintro; exact Hpre
  iintro !> ⟨%st', %ui, %ut, %ur, Hl, Hbl, HPr, #HHk, %Hr⟩
  iapply HΦ
  iexists st'
  iframe Hl Hbl HPr HHk Hpay
  ipureintro; exact hookSaveStep_of_run hH Hr

/-- I-L. An ordinary backend is available at every nonzero save. -/
theorem ci_saveSpecC (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (hH : storage.hooksParams P) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF) (Hk : Data → IProp GF)
    (hHk : ∀ (S : Data) (m : MetaCI), metaIs S m →
      (iprop(□ (Hc (rbData P S) m.1 ∨ applyRetired γA)) : IProp GF) ⊢ □ Hk S) (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isBackend γ P W Pk b Pb ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (srvCIP cl γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      regdOrLink γA γ ∗ lkCertW γA Lk Pr Hc ⊢
      storage.saveSpec γ P (batchLockInv γA (metaTMR cl γA.ph γ P Ir Q)) b t
        ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩ Pr Hk := by
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hrl, #Hlc⟩
  iapply ci_saveSpecCG (Rw := Rw) cl hSave hPut hUR hID hName hSafe γA ci γ P W Pk b t hP hH Lk Ir Q hQ
    Pr Hc Hk hHk Pb
  iframe Hpkg Hsch Hcpkg Ht Hci Htp Hinv Hrl Hlc
  iintro !> %_ %_ %_ _; iexact Hb

/-- `ci_saveSpecC` at the trivial lock resource and certificate. -/
theorem ci_saveSpec (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (hH : storage.hooksParams P) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isBackend γ P W Pk b ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (srvCIP cl γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      regdOrLink γA γ ⊢
      storage.saveSpec γ P (batchLockInv γA (metaTMR cl γA.ph γ P Ir Q)) b t
        ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩ := by
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hrl⟩
  ihave #Hlc := lkCertW_true (GF := GF) γA Lk
  iapply (ci_saveSpecC (Rw := Rw) cl hSave hPut hUR hID hName hSafe γA ci γ P W Pk b t hP hH Lk Ir Q hQ
      (fun _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ => iprop(True))
      (fun _ _ _ => by iintro -; imodintro; itrivial))
  iframe #

/-- **The consistent index's save opening the stored-index window** (D22 the stored-index window,
2026-10-23; `notes/decisions.md`, "D22 the stored-index window carried out"): `ci_hook_backend_run`
at the request of the apply thread at `s` (`ci = s.k`, nothing in flight), whose state it
takes: the save stores `s.k` (nothing with `ci` 0) and freezes the protocol (`commit_freeze_au`); the apply thread gets
`freezeY γA s`. -/
theorem ci_hook_freeze_run (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (st : BSess) (s : ApplyState) (hps : s.pending = false) (Lk : TLink GF := TLink.triv)
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (qo : Option Qp := none)
    -- (I-L; option (b), applyAll's callees, 2026-12-14) the index's pair predicate (default `srvCIP cl`; saved
    -- restart: `ciSavedAt g cl`) and its projection to `srvCIP` (`ciSavedAt`'s first conjunct)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP cl)
    (hCP : ∀ greg gdn k tm rt, CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt := by
      intros; iintro H; iexact H) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isBackend γ P W Pk b Pb ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      {{ batchLocked γ P b st ∗ batchLockInv γA (metaTMR cl γA.ph γ P (iprop(True)) Q) ∗ applyThreadOpt γA qo s ∗
          ⌜hookPre P st⌝ }}
        (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeSave"))
          (Val #(interface.mkOk (go.GoType.PointerType batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ (st' : BSess) (ui ut ur : Bool), batchLocked γ P b st' ∗
          batchLockInv γA (metaTMR cl γA.ph γ P (iprop(True)) Q) ∗ freezeYOpt γA qo s ∗ ⌜hookRun P st st' ui ut ur ∧ storage.saveAtZero st st'⌝ }} := by
  apply texan_of_strong _ _ _ _ _ (by rfl)
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv⟩ %Φ ⟨Hl, Hbl, Hst, %Hpre⟩ HΦ
  iunfold batchLockInv at Hbl
  icases Hbl with ⟨%mm, Hmt, HTM, Hpend, #Hreg, #Htm0⟩
  icases metaTMR_agree (Q := Q) cl γA.ph γ hP b st mm $$ [$Hl $HTM] with ⟨Hl, Hhk, %Hmm, Hck, #Hrk, HIr⟩
  imod token_alloc with ⟨%γi, Hti⟩
  imod token_alloc with ⟨%γt, Htt⟩
  imod token_alloc with ⟨%γr, Htr⟩
  ihave #Hw := hookTM_writer hPut hUR hID hName hSafe γ P W Pk b t st γi γt γr (metaRaftTermOf st.S) hP
    Hpre (Pb := Pb) $$ [$Hpkg $Hsch $Hb $Ht]
  ihave #Hwr := hookTM_rtWriter hPut hID hName hSafe γ P W Pk b t st γi γt γr hP Hpre (Pb := Pb) $$
    [$Hpkg $Hsch $Hb $Ht]
  ihave HTM : hookTM γ P b st γi γt γr mm (metaRaftTermOf st.S) $$ [Hl Hhk]
  · unfold hookTM
    iexists st, false, false, false
    iframe Hl Hhk
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitr; · itrivial
    isplitr; · itrivial
    isplitr; · itrivial
    ipureintro; exact ⟨Hmm, by trivial, by trivial, hookRun_refl P st, fun _ _ _ => True.intro⟩
  imod applyRegd_of_threadOpt (Rw := Rw) γA qo s Lk $$ Hinv Hst with ⟨Hst, #Hrg⟩
  imod regd_mt_ge (Rw := Rw) γA mm.1 Lk $$ Hinv Hrg Hmt with ⟨Hmt, %Hge⟩
  iapply wp_fupd
  iapply (hSave ci γA.ci (CIP γA.reg γA.dn) (btIface t) (hookTM γ P b st γi γt γr) (token γi) (token γt)
    (token γr) mm (metaRaftTermOf st.S)) $$
    [HTM Hti Htt Htr] [Hmt Hpend Hst HΦ HIr Hck]
  · iframe Hcpkg Hci HTM Hti Htt Htr
  iapply (commit_freeze_auOpt (Rw := Rw) (Lk := Lk) γA qo mm s _ hps) $$ Hinv Hmt Hpend Hst
  iintro %k %s' %Hmono %Hok Hmt Hpend #Hwd HY
  isplitr
  · ipureintro; exact Hmono
  isplitr; · iintro !> %_; iframe Hw Hwr
  iintro %tm %rtm #HP0 #HrsP HTM
  ihave #HP : (⌜k = W64 0⌝ ∨ □ srvCIP cl γA.reg γA.dn k tm rtm) $$ []
  · icases HP0 with (%h0 | #H0)
    · ileft; ipureintro; exact h0
    · iright; imodintro; iapply (hCP _ _ _ _ _); iexact H0
  ihave %hrs := applyRegdF_rs γA $$ Hreg
  ihave #HrsP : rsP (GF := GF) γA.ph.rs rtm $$ [HrsP]
  · rw [hrs]; iexact HrsP
  unfold hookTM
  icases HTM with ⟨%st', %ui, %ut, %ur, Hl, Hhk, -, -, -, %Hm'⟩
  imod (hook_pairP (Rw := Rw) cl γA mm k tm rtm Hge Hmono Lk) $$ Hinv Hrg Hmt HP with ⟨Hmt, #HP', %Hb⟩
  ihave Hck : metaCk (GF := GF) γA.ph P st'.S $$ [Hck]
  · unfold metaCk; rw [claimOfP_congr Hm'.2.2.1]; iexact Hck
  imod (metaTMR_after_save (Q := Q) (hQ := hQ) cl γA.ph γ P mm k tm rtm st'.S (metaRaftTermOf st.S) Hm'.1
      Hm'.2.1 Hb Hmono) $$
    Htp Hhk Hck Hrk HP' HrsP HIr with HTMR
  imodintro
  iapply HΦ
  iexists st', ui, ut, ur
  iframe Hl HY
  isplitl
  · unfold batchLockInv
    iexists (metaAfterSave mm k tm)
    rw [metaAfterSave_fst]
    iframe Hmt Hpend Hreg
    isplitl [HTMR]
    · iexact HTMR
    iapply termOk_after_save γA mm k tm $$ Htm0 Hwd
  · ipureintro
    refine ⟨Hm'.2.2.2.1, ?_⟩
    exact hookTM_saveAtZero st st' mm k tm rtm Hmm Hm'.1 Hm'.2.2.2.2

/-- **The consistent index's save opening the stored-index window, as the server's hook's indexer
save** (`storage.saveReq`; D22 the stored-index window, 2026-10-23): `ci_saveSpec` serving the
apply thread's request `applyThread γA s ⇒ freezeY γA s`. -/
theorem ci_saveFreeze (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (hH : storage.hooksParams P) (s : ApplyState) (hps : s.pending = false) (Lk : TLink GF := TLink.triv)
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (qo : Option Qp := none)
    -- (I-L; option (b), applyAll's callees, 2026-12-14) the index's pair predicate (default `srvCIP cl`; saved
    -- restart: `ciSavedAt g cl`) and its projection to `srvCIP` (`ciSavedAt`'s first conjunct)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP cl)
    (hCP : ∀ greg gdn k tm rt, CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt := by
      intros; iintro H; iexact H) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isBackend γ P W Pk b ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      storage.saveReq γ P (batchLockInv γA (metaTMR cl γA.ph γ P (iprop(True)) Q)) b t
        ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩ (applyThreadOpt γA qo s) (freezeYOpt γA qo s) := by
  iintro #H
  unfold storage.saveReq
  iintro !> %st %stop %m %u %Φ !> ⟨Hl, Hbl, Hst, -, %Hpre, Hpay⟩ HΦ
  iapply (ci_hook_freeze_run (Lk := Lk) (Q := Q) (hQ := hQ) (Rw := Rw) cl hSave hPut hUR hID hName hSafe γA ci γ P W Pk b t hP st s hps (qo := qo) (CIP := CIP) (hCP := hCP))
    $$ H [Hl Hbl Hst]
  · iframe Hl Hbl Hst; ipureintro; exact Hpre
  iintro !> ⟨%st', %ui, %ut, %ur, Hl, Hbl, HY, %Hr⟩
  iapply HΦ
  iexists st'
  iframe Hl Hbl HY Hpay
  repeat (isplitr; · itrivial)
  ipureintro; exact hookSaveStep_of_run hH Hr

end hook

end EtcdGrove
end Perennial
