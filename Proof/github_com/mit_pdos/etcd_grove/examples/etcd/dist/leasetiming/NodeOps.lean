/-
Lean-first (no Rocq counterpart).

# The lease-timing nodes' linearization points, on the nodes' invariant (#90, P3)

`notes/lease-timing-scw-proof.md`, "Phase 5". What `WriterOp`'s proof (and the cache's) fires the slot update with,
inside the KV client's updates, on the nodes' invariant (`ltNodeShare`, `NodeInv.lean`):

- the outputs: `putOut ok` (a guarded Put's: `EvApplied` if the guard held, else `EvRefused`), `readOut v` (a Get's:
  `EvRead` and the value), and their base steps (`baseStep_put`, `baseStep_read`, `baseStep_other`);
- `kvOpStep_put1`: a transaction whose `Then` is one put at no lease and whose `Else` is empty commits that put if its
  guard holds, else changes nothing; `ltTie_put1`: it keeps the tie at the base set accordingly;
- `ltBase_agree`, `ltBase_put`: the base's two halves agree, and are set together;
- `ltNode_putAu`: the writer's (and the owner's) guarded Put: the slot update `ltLin` of a Put fires inside the
  transaction's one-shot update, at the guard's output, the base set with the KV;
- `ltNode_readAu`: a Get's persistent slot update fires inside the persistent read update, at the KV's value; the read
  update's result must be persistent, so it is an invariant at `ltRdN` holding the slot update's result or the caller's
  token (`token γt`), and `ltRd_take` takes the result out with the token;
- `ltNode_fireKeep`: an input whose step keeps the base (an Idle, any kind other than Get and Put) fires its slot update
  at once, at the node's output.

Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.NodeRight

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProofMode
open go_etcd_io.etcd.server.v3.etcdserver etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc

/-! ## Pure part -/

section pure
variable [GooseExts]

/-- A guarded Put's output: `EvApplied` (4) if the guard held, else `EvRefused` (5). -/
def putOut (ok : Bool) : Output := ⟨false, if ok then W64 4 else W64 5, []⟩

/-- A Get's output: `EvRead` (3) and the value. -/
def readOut (v : GoString) : Output := ⟨false, W64 3, v⟩

/-- The value of `k` in `σ` (`""` if absent). -/
def kvVal (σ : KVState) (k : GoString) : GoString := ((kvAt σ k).map EtcdKv.value).getD []

theorem putOut_bytes (ok : Bool) : (outputBytes (putOut ok)).length < 2 ^ 63 := by
  cases ok <;> simp [outputBytes, putOut, encBool, encU64_length, encStr]

theorem readOut_bytes (v : GoString) (h : v.length ≤ 256) : (outputBytes (readOut v)).length < 2 ^ 63 := by
  simp [outputBytes, readOut, encBool, encU64_length, encStr]
  omega

/-- A Put's step at the guard's output. -/
theorem baseStep_put (st : Base) (i : Input) (hk1 : i.Kind' = W64 1) (ok : Bool) :
    baseStep st i (putOut ok) (if ok then setB st i.Key' i.Val' else st) := by
  refine ⟨putOut_bytes ok, ?_⟩
  rw [if_neg (by rw [hk1]; decide)]
  cases ok
  · simp [putOut, hk1]
  · simp [putOut, hk1]

/-- A Get's step at the base's value. -/
theorem baseStep_read (st : Base) (i : Input) (hk0 : i.Kind' = W64 0) (h : (st i.Key').length ≤ 256) :
    baseStep st i (readOut (st i.Key')) st := by
  refine ⟨readOut_bytes _ h, ?_⟩
  rw [if_pos hk0]
  exact ⟨rfl, Or.inr rfl⟩

/-- An input other than a Get and a Put keeps the base, at any output that fits. -/
theorem baseStep_other (st : Base) (i : Input) (o : Output) (hk0 : i.Kind' ≠ W64 0) (hk1 : i.Kind' ≠ W64 1)
    (hb : (outputBytes o).length < 2 ^ 63) : baseStep st i o st := by
  refine ⟨hb, ?_⟩
  rw [if_neg hk0, if_neg (fun h => hk1 h.1)]

/-- **A transaction of one put at no lease, with an empty `Else`**: the put if the guard holds, else nothing. -/
theorem kvOpStep_put1 (σ : KVState) (t : TxnModel) (k v : GoString)
    (ht : t.thenOps = [.put k v (W64 0)]) (he : t.elseOps = []) :
    kvOpStep (.txn t) σ = if txn.txnOk σ.kvs t then σ.commit [.put k v (W64 0)] else σ := by
  simp only [kvOpStep]
  cases hok : txn.txnOk σ.kvs t
  · have hb : t.branch false = [] := by simp [TxnModel.branch, he]
    simp only [txn.srvRunTxn, hok, hb, txn.srvOps_nil]
    simp [KVState.commit_nil]
  · have hb : t.branch true = [.put k v (W64 0)] := by simp [TxnModel.branch, ht]
    have hc : txn.PathsIgnOk σ.kvs (t.branch true) ∧ txn.PathsLeaseOk σ.kvs σ.leases.ids (t.branch true) := by
      rw [hb]; simp [txn.PathsIgnOk, txn.PathIgnOk, txn.PathsLeaseOk, txn.PathLeaseOk]
    rw [if_pos hc]
    simp only [txn.srvRunTxn, hok, hb, txn.srvOps_cons, txn.srvOps_nil]
    simp [txn.srvOp]

/-- **The tie across such a transaction**, at the base set if the guard held. -/
theorem ltTie_put1 {σ : KVState} {st : Base} (h : ltTie σ st) (t : TxnModel) (k v : GoString)
    (ht : t.thenOps = [.put k v (W64 0)]) (he : t.elseOps = []) (hv : v.length ≤ 256) (hk : k ∈ ltRegKeys) :
    ltTie (kvOpStep (.txn t) σ) (if txn.txnOk σ.kvs t then setB st k v else st) := by
  rw [kvOpStep_put1 σ t k v ht he]
  cases txn.txnOk σ.kvs t
  · simpa using h
  · simpa using ltTie_commit_put h k v hv hk

/-- **R2 across a writer's guarded Put that applied** (`CreateRevision(k/own) = 0`): no ownership branch is of `k`
(its `k/own` is created), and the others keep theirs (the put changes the register key `k` only). -/
theorem ownAt_put1 {σ : KVState} {st : Base} (t : TxnModel) (k v : GoString)
    (ht : t.thenOps = [.put k v (W64 0)]) (he : t.elseOps = []) (hk : k ∈ ltRegKeys)
    (hok : txn.txnOk σ.kvs t = true)
    (hg : ∀ kv, kvAt σ (k ++ go!"/own") = some kv → kv.createRev = W64 0)
    {L : w64} {k' v' : GoString} (h : ownAt σ st L k' v') :
    ownAt (kvOpStep (.txn t) σ) (setB st k v) L k' v' := by
  rw [kvOpStep_put1 σ t k v ht he]
  simp only [hok, ↓reduceIte]
  obtain ⟨hl, ⟨kv, hkv, hkl, hc⟩, hs⟩ := h
  by_cases hkk : k' = k
  · subst hkk; exact absurd (hg kv hkv) hc
  · refine ⟨by rw [KVState.commit_leases]; exact hl, ⟨kv, ?_, hkl, hc⟩, by rw [setB_ne _ _ hkk]; exact hs⟩
    have hne : k ≠ k' ++ go!"/own" := fun e => own_notMem_ltRegKeys k' (e ▸ hk)
    unfold kvAt at hkv ⊢
    rw [findKey_commit]
    simp only [mvcc.applyChanges, List.foldl_cons, List.foldl_nil, mvcc.applyChange]
    rw [mvcc.findKey_putKv_other σ.kvs_sorted _ (k' ++ go!"/own") k v _ hne]
    exact hkv

/-- R2 across that Put when its guard failed: nothing changed. -/
theorem ownAt_put1_false {σ : KVState} {st : Base} (t : TxnModel) (k v : GoString)
    (ht : t.thenOps = [.put k v (W64 0)]) (he : t.elseOps = []) (hok : txn.txnOk σ.kvs t = false)
    {L : w64} {k' v' : GoString} (h : ownAt σ st L k' v') : ownAt (kvOpStep (.txn t) σ) st L k' v' := by
  rw [kvOpStep_put1 σ t k v ht he]
  simpa [hok] using h

/-- `baseOf` of a write appended is the base set. -/
theorem baseOf_snoc (w : List (GoString × GoString)) (k v : GoString) :
    baseOf (w ++ [(k, v)]) = setB (baseOf w) k v := by
  simp [baseOf, List.foldl_append]

/-- The mask the nodes' slot update runs at is a KV client update's, the nodes' invariant out. -/
theorem ltEop_mask : (⊤ \ ltEop : CoPset) = ((⊤ \ ↑srvRaftN) \ ↑kvN) \ ↑ltNodeN := by
  apply CoPset.ext
  intro p
  simp only [ltEop, CoPset.in_diff, CoPset.in_union, not_or, and_assoc]

end pure

/-! ## The firings -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The read results' invariants' namespace. -/
def ltRdN : Namespace := nroot.@"ltRd"

/-- **The base's halves agree.** -/
theorem ltBase_agree (γ : LtNames) (st st0 : Base) :
    ltBase (GF := GF) γ st ∗ ltBase γ st0 ⊢ ⌜st0 = st⌝ := by
  unfold ltBase
  iintro ⟨⟨%w, Hw, %hw⟩, ⟨%w0, Hw0, %hw0⟩⟩
  ihave %Heq := ghostVar_agree _ _ _ _ _ $$ Hw Hw0
  ipureintro
  rw [← hw, ← hw0, Heq]

/-- **The base's halves set together** at `k`. -/
theorem ltBase_put (E : CoPset) (γ : LtNames) (st : Base) (k v : GoString) :
    ltBase (GF := GF) γ st ∗ ltBase γ st ⊢ |={E}=> ltBase γ (setB st k v) ∗ ltBase γ (setB st k v) := by
  unfold ltBase
  iintro ⟨⟨%w, Hw, %hw⟩, ⟨%w0, Hw0, %hw0⟩⟩
  ihave %Heq := ghostVar_agree _ _ _ _ _ $$ Hw Hw0
  subst Heq
  imod ghostVar_update_halves (GF := GF) (w ++ [(k, v)]) γ.b _ _ $$ Hw Hw0 with ⟨Hw, Hw0⟩
  imodintro
  isplitl [Hw]
  · iexists w ++ [(k, v)]
    iframe Hw
    ipureintro; rw [baseOf_snoc, hw]
  · iexists w ++ [(k, v)]
    iframe Hw0
    ipureintro; rw [baseOf_snoc, hw]

/-- **The guarded Put's update** (see the file header). -/
theorem ltNode_putAu (γ : LtNames) (γn : LtNodeNames) (Γ : DistView) (i : Input) (hk1 : i.Kind' = W64 1)
    (hin : ltInOk i) (t : TxnModel) (ht : t.thenOps = [.put i.Key' i.Val' (W64 0)]) (he : t.elseOps = [])
    (hg : ∀ σ : KVState, txn.txnOk σ.kvs t = true →
      ∀ kv, kvAt σ (i.Key' ++ go!"/own") = some kv → kv.createRev = W64 0)
    (Φ : Output → IProp GF) :
    inv ltNodeN (ltNodeBody (GF := GF) γ γn Γ) ⊢ ltLin γ ltEop i Φ -∗
      AU <{ ∃∃ (σ : KVState), etcdKV Γ.kv σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV Γ.kv (kvOpStep (.txn t) σ) ∗ ⌜kvRoom σ⌝, COMM Φ (putOut (txn.txnOk σ.kvs t)) }> := by
  have Hm := ltNodeN_kvMask
  unfold ltLin
  rw [ltEop_mask]
  iintro #Hinv HL
  iauintro
  unfold atomic_acc
  iinv Hinv with >Hi Hclose
  iunfold ltNodeBody at Hi
  icases Hi with ⟨%σ, %st, Hσ, Hb, %Ht, Ho⟩
  ihave HL := aupd_aacc $$ HL
  unfold atomic_acc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at HL
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  imod HL with ⟨%st0, Hb0, HL⟩
  ihave %Hst := ltBase_agree γ st st0 $$ [Hb Hb0]
  · iframe Hb Hb0
  subst Hst
  imodintro
  iexists σ
  iframe Hσ
  isplit
  · -- abort: the slot update aborts, the invariant is closed as it was
    iintro Hσ
    icases HL with ⟨HL, -⟩
    imod HL $$ Hb0 with HL
    imod Hclose $$ [Hσ Hb Ho] with -
    · inext
      unfold ltNodeBody
      iexists σ, st0
      iframe Hσ Hb Ho
      ipureintro; exact Ht
    imodintro
    iexact HL
  · -- commit: the slot update commits at the guard's output, the base set with the KV
    iintro ⟨Hσ, %-⟩
    icases HL with ⟨-, HL⟩
    cases hok : txn.txnOk σ.kvs t
    · imod HL $$ %(putOut false) %st0 [Hb0] with HΦ
      · iframe Hb0
        ipureintro
        simpa using baseStep_put st0 i hk1 false
      imod Hclose $$ [Hσ Hb Ho] with -
      · inext
        unfold ltNodeBody
        iexists kvOpStep (.txn t) σ, st0
        iframe Hσ Hb
        isplitr
        · ipureintro
          simpa [hok] using ltTie_put1 Ht t i.Key' i.Val' ht he hin.2 hin.1
        · iapply ltOwn_mono γn Γ σ _ st0 st0
            (fun L k v h => ownAt_put1_false t i.Key' i.Val' ht he hok h) $$ Ho
      imodintro
      iexact HΦ
    · imod ltBase_put (GF := GF) ∅ γ st0 i.Key' i.Val' $$ [Hb Hb0] with ⟨Hb, Hb0⟩
      · iframe Hb Hb0
      imod HL $$ %(putOut true) %(setB st0 i.Key' i.Val') [Hb0] with HΦ
      · iframe Hb0
        ipureintro
        simpa using baseStep_put st0 i hk1 true
      imod Hclose $$ [Hσ Hb Ho] with -
      · inext
        unfold ltNodeBody
        iexists kvOpStep (.txn t) σ, setB st0 i.Key' i.Val'
        iframe Hσ Hb
        isplitr
        · ipureintro
          simpa [hok] using ltTie_put1 Ht t i.Key' i.Val' ht he hin.2 hin.1
        · iapply ltOwn_mono γn Γ σ _ st0 _
            (fun L k v h => ownAt_put1 t i.Key' i.Val' ht he hin.1 hok (hg σ hok) h) $$ Ho
      imodintro
      iexact HΦ

/-- **A Get's persistent update** (see the file header): its result at `σ` is the invariant holding the slot update's
result at the KV's value of the key, or the caller's token. -/
theorem ltNode_readAu (γ : LtNames) (γn : LtNodeNames) (Γ : DistView) (i : Input) (hk0 : i.Kind' = W64 0)
    (hin : ltInOk i) (Φ : Output → IProp GF) (γt : GName) :
    inv ltNodeN (ltNodeBody (GF := GF) γ γn Γ) ⊢ □ ltLin γ ltEop i Φ -∗
      kvReadAu Γ.kv (fun σ => inv ltRdN (iprop(Φ (readOut (kvVal σ i.Key')) ∨ token γt))) := by
  have Hm := ltNodeN_kvMask
  unfold ltLin
  rw [ltEop_mask]
  iintro #Hinv #HL
  unfold kvReadAu kvAu
  imodintro
  iauintro
  unfold atomic_acc
  iinv Hinv with >Hi Hclose
  iunfold ltNodeBody at Hi
  icases Hi with ⟨%σ, %st, Hσ, Hb, %Ht, Ho⟩
  ihave HL' := aupd_aacc $$ HL
  unfold atomic_acc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at HL'
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  imod HL' with ⟨%st0, Hb0, HL'⟩
  ihave %Hst := ltBase_agree γ st st0 $$ [Hb Hb0]
  · iframe Hb Hb0
  subst Hst
  imodintro
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    icases HL' with ⟨HL', -⟩
    imod HL' $$ Hb0 with -
    imod Hclose $$ [Hσ Hb Ho] with -
    · inext
      unfold ltNodeBody
      iexists σ, st0
      iframe Hσ Hb Ho
      ipureintro; exact Ht
    imodintro
    itrivial
  · iintro ⟨Hσ, %-⟩
    icases HL' with ⟨-, HL'⟩
    have hv : st0 i.Key' = kvVal σ i.Key' := (Ht.2.1 i.Key' hin.1).1
    have hl : (st0 i.Key').length ≤ 256 := (Ht.2.1 i.Key' hin.1).2.2
    imod HL' $$ %(readOut (st0 i.Key')) %st0 [Hb0] with HΦ
    · iframe Hb0
      ipureintro
      exact baseStep_read st0 i hk0 hl
    imod inv_alloc ltRdN _ (iprop(Φ (readOut (kvVal σ i.Key')) ∨ token γt)) $$ [HΦ] with #Hq
    · inext
      ileft
      rw [← hv]
      iexact HΦ
    imod Hclose $$ [Hσ Hb Ho] with -
    · inext
      unfold ltNodeBody
      iexists σ, st0
      iframe Hσ Hb Ho
      ipureintro; exact Ht
    imodintro
    imodintro
    iexact Hq

/-- **A read's result taken out** with the caller's token. -/
theorem ltRd_take (P : IProp GF) (γt : GName) (E : CoPset) (hE : (↑ltRdN : CoPset) ⊆ E) :
    ⊢ inv ltRdN (iprop(P ∨ token γt)) -∗ token γt ={E}=∗ ▷ P := by
  iintro #Hq Ht
  iinv Hq with Hi Hclose
  icases Hi with (HP | Ht2)
  · imod Hclose $$ [Ht] with -
    · inext
      iright
      iexact Ht
    imodintro
    iexact HP
  · imod Ht2 with Ht2
    iexfalso
    iapply token_exclusive γt $$ Ht Ht2

/-- **An input whose step keeps the base fires at once** (see the file header). -/
theorem ltNode_fireKeep (γ : LtNames) (γn : LtNodeNames) (Γ : DistView) (i : Input) (o : Output)
    (Φ : Output → IProp GF) (hb : ∀ st, baseStep st i o st) :
    inv ltNodeN (ltNodeBody (GF := GF) γ γn Γ) ⊢ ltLin γ ltEop i Φ ={⊤}=∗ Φ o := by
  have hsub : (⊤ \ ltEop : CoPset) ⊆ ⊤ \ ↑ltNodeN := by
    intro p hp
    simp only [ltEop, CoPset.in_diff, CoPset.in_union, not_or] at hp ⊢
    exact ⟨hp.1, hp.2.2⟩
  unfold ltLin
  iintro #Hinv HL
  iinv Hinv with >Hi Hclose
  iunfold ltNodeBody at Hi
  icases Hi with ⟨%σ, %st, Hσ, Hb, %Ht, Ho⟩
  imod (fupd_mask_subseteq hsub) with Hback
  ihave HL := aupd_aacc $$ HL
  unfold atomic_acc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at HL
  imod HL with ⟨%st0, Hb0, HL⟩
  ihave %Hst := ltBase_agree γ st st0 $$ [Hb Hb0]
  · iframe Hb Hb0
  subst Hst
  icases HL with ⟨-, HL⟩
  imod HL $$ %o %st0 [Hb0] with HΦ
  · iframe Hb0
    ipureintro; exact hb st0
  imod Hback with -
  imod Hclose $$ [Hσ Hb Ho] with -
  · inext
    unfold ltNodeBody
    iexists σ, st0
    iframe Hσ Hb Ho
    ipureintro; exact Ht
  imodintro
  iexact HΦ

end defs

end leasetiming
end EtcdGrove
end Perennial
