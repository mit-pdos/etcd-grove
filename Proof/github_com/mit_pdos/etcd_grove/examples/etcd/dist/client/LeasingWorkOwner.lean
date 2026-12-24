/-
What the leasing workload's owner of a key keeps (#102 item 14): the key's token of its leasing KV, exact, and the
ledger's holder of the key, at the revision of what the cache holds. `lwOwns_get`: every answer of `Get` tells
`leasedAt`, and keeps it. `lwOwns_commit`: so does a transaction of one put or delete of the key. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LeasingWorkDefs
public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeaseSends

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode client leasing mvcc txn
open go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

/-- One key. -/
def lwOnly (k : GoString) : GoString → Bool := fun k' => decide (k' = k)

/-- **An entry the owner tracks**: its key-value has no lease, positive revisions, and is no newer than the
entry's header. -/
def lwVal (w : LeaseVal) : Prop :=
  ∀ c, w.kv = some c → c.lease = W64 0 ∧ 0 < sint.Z c.createRev ∧ 0 < sint.Z c.modRev ∧
    sint.Z c.modRev ≤ sint.Z w.hm.revision

theorem lwVal_upd {w : LeaseVal} (h : lwVal w) (hm : HdrM) (k v : GoString)
    (h0 : 0 < sint.Z hm.revision) (hlt : sint.Z w.hm.revision < sint.Z hm.revision) :
    lwVal (w.upd hm k v) ∧ (w.upd hm k v).hm = hm := by
  unfold LeaseVal.upd
  cases hk : w.kv with
  | none =>
    have h1 : sint.Z (W64 0) < sint.Z hm.revision := h0
    simp only [Option.getD_none, h1, ↓reduceIte]
    refine ⟨fun c hce => ?_, trivial⟩
    simp only [Option.some.injEq] at hce
    subst hce
    exact ⟨rfl, h0, h0, Int.le_refl _⟩
  | some c0 =>
    have h1 : sint.Z c0.modRev < sint.Z hm.revision := by have := (h c0 hk).2.2.2; omega
    simp only [Option.getD_some, h1, ↓reduceIte]
    refine ⟨fun c hce => ?_, trivial⟩
    simp only [Option.some.injEq] at hce
    subst hce
    exact ⟨(h c0 hk).1, (h c0 hk).2.1, h0, Int.le_refl _⟩

theorem lwVal_del {w : LeaseVal} (hm : HdrM) (hle : sint.Z w.hm.revision ≤ sint.Z hm.revision) :
    lwVal (w.del hm) ∧ (w.del hm).hm = hm := by
  unfold LeaseVal.del
  simp only [hle, ↓reduceIte]
  exact ⟨fun c hc => (by cases hc), trivial⟩

/-- A plain get of a tracked entry answers its key-value. -/
theorem lwVal_get {w : LeaseVal} (h : lwVal w) (k : GoString) : w.get (opGetModel k []) = w.kv := by
  unfold LeaseVal.get
  cases hk : w.kv with
  | none => rfl
  | some c =>
    have hc := h c hk
    have h1 : 0 ≤ sint.Z c.modRev := by omega
    have h2 : 0 ≤ sint.Z c.createRev := by omega
    simp [op_simps, h1, h2]

/-! ## The writes -/

/-- **A write of the workload**: a put of `k` without options, or a delete of `k`. -/
def lwWrite (k : GoString) (o : OpFull) (top : TxnOp) : Prop :=
  (∃ v, o = opPutModel k v [] ∧ top = .put k v (W64 0)) ∨
    (o = opDeleteModel k [] ∧ top = .delete (opDeleteModel k []))

/-- `owner.Txn(ctx).Then(op)`. -/
def lwBuild (o : OpFull) : LTxnBuild :=
  { cmps := [], thenOs := [o], elseOs := [], cif := false, cthen := true, celse := false }

/-- **What the workload's leasing KVs commit**: leasing's own transactions, and the workload's writes of data keys. -/
def lwTxn : TxnModel → Prop :=
  leasingTxn lwPfx fun t => ∃ k o top, LeasingDataKey lwPfx k ∧ lwWrite k o top ∧ t = singleTxn top

theorem lwWrite_op {k : GoString} {o : OpFull} {top : TxnOp} (h : lwWrite k o top) :
    txnOpOf o = some top ∧ o.key = k ∧ o.base.rangeEnd = [] ∧ (o.t = W64 2 ∨ o.t = W64 3) ∧
      writesKey k top ∧ ∀ k', k' ≠ k → opSkips k' top := by
  rcases h with ⟨v, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by simp [op_simps], by simp [op_simps], by simp [op_simps], by simp [op_simps],
      by simp [writesKey, opTarget], fun k' h => h.symm⟩
  · refine ⟨by simp [op_simps], by simp [op_simps], by simp [op_simps], by simp [op_simps],
      by simp [writesKey, opTarget, op_simps], fun k' h => ?_⟩
    simp [opSkips, op_simps, Perennial.EtcdGrove.inRange, h]

/-- The workload's writes fit any bounds that hold their key and value. -/
theorem lwShape {k : GoString} {o : OpFull} {top : TxnOp} {K E V : Nat} (h : lwWrite k o top) (hk : k.length ≤ K)
    (hv : o.val.length ≤ V) : OpShape K E V o := by
  have hw := lwWrite_op h
  exact ⟨by rw [hw.2.1]; exact hk, by rw [hw.2.2.1]; exact Nat.zero_le _, hv⟩

theorem lwBuild_sizeOk {k : GoString} {o : OpFull} {top : TxnOp} (h : lwWrite k o top) (hk : k.length ≤ 2 ^ 20)
    (hv : o.val.length ≤ 2 ^ 20) : (lwBuild o).sizeOk lwPfx := by
  refine ⟨2 ^ 20, by simp [lwBuild], ?_, by simp [lwBuild, lwPfx]⟩
  intro o' ho'
  simp only [lwBuild, List.append_nil, List.mem_singleton] at ho'
  subst ho'; exact lwShape h hk hv

theorem lwBuild_run (r : w64) (s : List EtcdKv) (o : OpFull) (top : TxnOp) :
    runTxn r s ((lwBuild o).model [top] []) = (true, (runOps r s [top]).1, (runOps r s [top]).2) := by
  simp [runTxn, lwBuild, LTxnBuild.model, TxnModel.branch]

/-- What the server's transaction of a write is: one the workload commits, and free for every other key. -/
theorem lwBuild_server [GooseExts] {k : GoString} {o : OpFull} {top : TxnOp} (h : lwWrite k o top) (hk : LeasingDataKey lwPfx k)
    {G : GoString → w64 → Prop} {t : TxnModel} (ht : isServerTxnOf lwPfx G ((lwBuild o).model [top] []) t) :
    lwTxn t ∧ ∀ k', k' ≠ k → txnFree lwPfx k' t := by
  refine ⟨ht.leasing ⟨k, o, top, hk, h, rfl⟩, fun k' hk' => ?_⟩
  obtain ⟨gs, fs, rfl, -, -⟩ := ht
  exact serverTxn_free _ gs fs ⟨(lwWrite_op h).2.2.2.2.2 k' hk', trivial⟩ trivial

section owns
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- **A record of a key outside `pfx` has no lease**, where only keys under `pfx` get one. -/
theorem kvOf_noLease (γ : KMNames) (R : List (List Change) → IProp GF) [∀ c, Timeless (R c)] (pfx k : GoString)
    (hW : ∀ l, γ.W l → LeasedUnder (fun k => pfx <+: k) l) (hk : LeasingDataKey pfx k) (r : w64) (s : List EtcdKv) :
    kmInvR γ R ∗ □ (etcdModelOfKV γ).etcdState r [] s ⊢
      |={⊤}=> ⌜∀ c, kvOf s k = some c → c.lease = W64 0⌝ := by
  rw [etcdModelOfKV_etcdState]
  iintro ⟨#Hinv, #HsP⟩
  icases (kmEtcdState_elim γ r [] s) $$ HsP with ⟨%L, #HL, %H⟩
  icases (kmLog_lb γ L) $$ HL with ⟨%l, #Hl, %Hp⟩
  imod (kmR_acc γ R l) $$ [$Hinv $Hl] with ⟨%c, HR, %Hc, Hclose⟩
  imod Hclose $$ [HR] with -
  · iexact HR
  imodintro
  ipureintro
  intro v hv
  have hl : LeasedUnder (fun k => pfx <+: k) L := by
    intro cs hcs
    rcases List.mem_cons.1 (Hp.subset hcs) with rfl | h
    · simp [leasedPuts]
    · exact hW c Hc.2 cs (Hc.1.subset h)
  have hs := hl.stateAt (P := fun k => pfx <+: k) (sint.Z r).toNat (by omega)
  obtain ⟨hm, hvk⟩ := kvOf_mem hv
  rw [H.2.2] at hm
  by_cases h0 : v.lease = W64 0
  · exact h0
  · have := hs v (mem_underPfx.1 hm).1 h0
    rw [hvk] at this
    exact absurd this hk

/-- A list of owned key-values, frozen. -/
theorem kvPtrsAt_of_own (cs : List CachedKv) :
    ([∗list] c ∈ cs, cachedKvOwn (GF := GF) c (DFrac.own 1)) ⊢
      |==> kvPtrsAt (cs.map CachedKv.p) (cs.map CachedKv.kv) := by
  have key : ∀ cs : List CachedKv, ([∗list] c ∈ cs, cachedKvOwn (GF := GF) c (DFrac.own 1)) ⊢
      |==> □ ∀ (i : Nat) (c : CachedKv), ⌜cs[i]? = some c⌝ -∗ kvValAt c.p c.kv := by
    intro cs
    induction cs with
    | nil =>
      iintro -
      imodintro; imodintro
      iintro %i %c %h
      simp at h
    | cons c cs ih =>
      iintro H
      icases (BigSepL.bigSepL_cons).1 $$ H with ⟨Hc, H⟩
      imod kvValAt_of_own c $$ Hc with #Hc
      imod ih $$ H with #H
      imodintro; imodintro
      iintro %i %c' %h
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; iexact Hc
      | succ i => simp only [List.getElem?_cons_succ] at h; iapply H $$ %i %c' %h
  iintro H
  imod key cs $$ H with #H
  imodintro
  unfold kvPtrsAt
  isplitl []
  · ipureintro; simp
  imodintro
  iintro %i %p %v %hp %hv
  rw [List.getElem?_map] at hp hv
  cases hc : cs[i]? with
  | none => rw [hc] at hp; simp at hp
  | some c =>
    rw [hc] at hp hv
    simp only [Option.map_some, Option.some.injEq] at hp hv
    subst hp hv
    iapply H $$ %i %c %hc

/-- The cache's reply, as the workload reads it. -/
theorem lwReply_of_fresh (ret : Loc) (hm : HdrM) (more : Bool) (count : w64) (kv : Option EtcdKv) :
    freshGetResp (GF := GF) ret hm more count kv ⊢ |==> lwReply ret hm.revision kv.toList := by
  unfold freshGetResp lwReply hdrFull
  iintro ⟨-, %h, %sl, %cs, Hh, ⟨-, -, -, #Hr, -, -⟩, Hk, Hs, -, Hcs, %He, -, -⟩
  ipersist Hh
  ipersist Hk
  ipersist Hs
  imod kvPtrsAt_of_own cs $$ Hcs with #Hcs
  rw [He]
  imodintro
  iexists h, sl, cs.map CachedKv.p
  iframe #

section model
variable [EM : EtcdModel GF]

/-- **What the owner of `k` keeps**, beside its holder at `n`: the token, exact, and what the cache holds was read at `n`. -/
def lwOwns (γo : LeasingNames) (k : GoString) (n : Nat) : IProp GF :=
  iprop(∃ F : GoString → Option LeaseVal, leasingToks γo (lwOnly k) F ∗ tokExact lwPfx k (F k) ∗
    etcdReached (W64 (n : Int)) ∗
    ⌜n < 2 ^ 63 ∧ ∀ w, F k = some w → lwVal w ∧ sint.Z w.hm.revision = (n : Int)⌝)

end model

/-- **A get of an owned key.** An error keeps what the owner has. An answer is `leasedAt` at its header's revision, at or
after the holder's. -/
theorem lwOwns_get (γ : KMNames) (ℓ : LeaseLedger) (γo : LeasingNames) (k : GoString) (n : Nat)
    (F : GoString → Option LeaseVal) (v' : Option LeaseVal) (ret : Loc) (err : GoInterface)
    (hpfx : ℓ.pfx = lwPfx) (hW : ∀ l, γ.W l → LeasedUnder (fun k => lwPfx <+: k) l) (hk : LeasingDataKey lwPfx k)
    (hin : k ∈ γo.keys) (hn : n < 2 ^ 63)
    (hF : ∀ w, F k = some w → lwVal w ∧ sint.Z w.hm.revision = (n : Int)) :
    letI := etcdModelOfKV (GF := GF) γ
    kmInvR (GF := GF) γ (leaseR ℓ) ∗ leaseHolder ℓ k n ∗ tokExact lwPfx k (F k) ∗ etcdReached (W64 (n : Int)) ∗
      leasingToks γo (lwOnly k) (tokSet F k v') ∗
      getOutcome γo lwPfx (W64 (n : Int)) (F k) v' (opGetModel k []) ret err ⊢
      |={⊤}=> ∃ n' : Nat, leaseHolder ℓ k n' ∗ lwOwns γo k n' ∗
        (⌜err ≠ GoInterface.nil⌝ ∨ ∃ (R : w64) (c : Option EtcdKv), ⌜err = GoInterface.nil ∧ (n' : Int) ≤ sint.Z R⌝ ∗
          lwReply (GF := GF) ret R c.toList ∗ leasedAt lwPfx k R c ∗ etcdReached R) := by
  letI := etcdModelOfKV (GF := GF) γ
  have hzn : sint.Z (W64 (n : Int)) = n := by word
  have hkey : (opGetModel k []).key = k := by simp [op_simps]
  iintro ⟨#Hinv, Hh, #Hex, #Hre, Htok, Hout⟩
  iunfold getOutcome at Hout
  rw [hkey]
  icases Hout with (⟨%Herr, Hacq⟩ | ⟨%Hv, Hout⟩)
  · -- acquired: the entry is new, and the holder moves to its revision
    iunfold getAcquired at Hacq
    icases Hacq with ⟨%e, #Hef, #Her, %He, Hr⟩
    obtain ⟨rfl, hkv, hrev, hlo⟩ := He
    rw [hzn] at hlo
    ihave #Hee := entryExact_acquired lwPfx k e hkv hrev $$ Hef
    iunfold entryFacts at Hef
    icases Hef with ⟨%s, #Hs, %Hs⟩
    ihave %Hrevs := EtcdModel.etcdState_revs e.rev [] s $$ Hs
    imod kvOf_noLease γ (leaseR ℓ) lwPfx k hW hk e.rev s $$ [$Hinv $Hs] with %Hl
    imod leaseHolder_advance γ ℓ k n e.rev s hlo $$ [$Hinv $Hh $Hs] with ⟨Hh, -⟩
    imod lwReply_of_fresh ret e.hm e.more e.count (getResult (opGetModel k []) e) $$ Hr with #Hr
    have hval : lwVal e.val := by
      intro c hc
      have hc' : kvOf s k = some c := by rw [Hs.2.1, ← hkv]; exact hc
      have h3 := Hrevs c (kvOf_mem hc').1
      refine ⟨Hl c hc', h3.1, by omega, ?_⟩
      have h4 := h3.2.2.1
      rw [hrev] at h4; exact h4
    have hres : getResult (opGetModel k []) e = e.kv := (getResult_val _ e).trans (lwVal_get hval k)
    rw [hres]
    ihave #Hat : iprop(leasedAt lwPfx k e.hm.revision e.kv) $$ []
    · rw [show leasedAt (GF := GF) lwPfx k e.hm.revision e.kv = leasedAt lwPfx k e.val.hm.revision e.val.kv from rfl]
      iapply leasedAt_of_exact lwPfx k e.val $$ Hee
    imodintro
    iexists (sint.Z e.rev).toNat
    iframe Hh
    have hr0 : 0 ≤ sint.Z e.rev := by omega
    have hrr : W64 (((sint.Z e.rev).toNat : Nat) : Int) = e.rev := by word
    isplitl [Htok]
    · unfold lwOwns
      iexists tokSet F k (some e.val)
      iframe Htok
      rw [tokSet_same, hrr]
      iframe Her
      isplitl []
      · unfold tokExact
        iintro %w %hw
        cases hw
        iexact Hee
      ipureintro
      refine ⟨by word, fun w hw => ?_⟩
      cases hw
      refine ⟨hval, ?_⟩
      · show sint.Z e.hm.revision = _
        rw [← hrev]; omega
    iright
    iexists e.hm.revision, e.kv
    iframe Hr
    isplitl []
    · ipureintro; exact ⟨Herr, by rw [← hrev]; omega⟩
    isplitl []
    · iexact Hat
    rw [← hrev]; iexact Her
  -- the token is as it was
  subst Hv
  ihave Hown : iprop(lwOwns γo k n) $$ [Htok]
  · unfold lwOwns
    iexists F
    rw [tokSet_id]
    iframe Htok
    iframe #
    ipureintro; exact ⟨hn, hF⟩
  icases Hout with (Hg | ⟨%Herr, Hg⟩ | ⟨%Herr, Hg⟩ | %Herr)
  · -- the client's own get
    iunfold kvGetResult at Hg
    icases Hg with (%Herr | ⟨%Herr, %r, %m, #Hrr, -, #Hrd, -, %Hb, Hkvs⟩)
    · imodintro
      iexists n
      iframe Hh Hown
      ileft; ipureintro; exact Herr
    have hip : (opGetModel k []).isPrefixGet [] = false := concurrency.keyOp_isPrefixGet [] k
    have hkr : (opGetModel k []).base.rev = W64 0 ∧
        KeyRangeUnder [] (opGetModel k []).key (opGetModel k []).base.rangeEnd :=
      ⟨by simp [op_simps], fun _ _ => List.nil_prefix⟩
    simp only [hip, Bool.false_eq_true, ↓reduceIte]
    iunfold getRespRange at Hkvs
    simp only [hkr, _root_.and_self, ↓reduceIte]
    icases Hkvs with ⟨%s, %sl, %ps, %kvs, #Hs, %Hwf, #Hkf, #Hsl, #Hps, %Hok⟩
    have hkvs := keyGet_kvs k s kvs Hwf Hok
    subst hkvs
    ihave #Hat := leasedAt_of_state lwPfx k r s $$ Hs
    iunfold getRespRev at Hrr
    icases Hrr with ⟨%hdr, #Hh1, -, #Hh2⟩
    imodintro
    iexists n
    iframe Hh Hown
    iright
    iexists r, kvOf s k
    iframe Hat Hrd
    isplitl []
    · ipureintro; exact ⟨Herr, by have := Hb.1 (by simp [op_simps]); omega⟩
    unfold lwReply
    iexists hdr, sl, ps
    iframe #
  · -- the cache's entry
    icases getCached_exact γo lwPfx k (F k) (opGetModel k []) ret hin $$ [$Hex $Hg] with ⟨%w, %more, %count, %Hw, #Hee, Hr⟩
    rw [lwVal_get (hF w Hw).1 k]
    imod lwReply_of_fresh ret w.hm more count w.kv $$ Hr with #Hr
    ihave #Hat := leasedAt_of_exact lwPfx k w $$ Hee
    imodintro
    iexists n
    iframe Hh Hown
    iright
    iexists w.hm.revision, w.kv
    iframe Hr Hat
    have hwn := (hF w Hw).2
    isplitl []
    · ipureintro; exact ⟨Herr, by omega⟩
    rw [show w.hm.revision = W64 (n : Int) by word]
    iexact Hre
  · -- not acquired: another client has the lease record
    iunfold getNotAcquired at Hg
    icases Hg with ⟨%r, %s, %hdr, %hm, %cnt, %Hb, #Hrd, #Hs, Hh1, #Hhf, Hbody⟩
    iunfold rangeBodyOwn at Hbody
    icases Hbody with ⟨%sl, %cs, %more, Hk, Hsl, -, Hcs, %Hok, -, -⟩
    ipersist Hh1
    ipersist Hk
    ipersist Hsl
    imod kvPtrsAt_of_own cs $$ Hcs with #Hcs
    have hkvs := keyGet_kvs k s _ Hb.2.2.2 Hok
    rw [hkvs]
    ihave #Hat := leasedAt_of_state lwPfx k r s $$ Hs
    iunfold hdrFull at Hhf
    icases Hhf with ⟨-, -, -, #Hrv, -, -⟩
    imodintro
    iexists n
    iframe Hh Hown
    iright
    iexists r, kvOf s k
    iframe Hat Hrd
    isplitl []
    · ipureintro; exact ⟨Herr, by have := Hb.2.2.1; omega⟩
    unfold lwReply
    iexists hdr, sl, cs.map CachedKv.p
    rw [← Hb.2.1]
    iframe #
  · imodintro
    iexists n
    iframe Hh Hown
    ileft; ipureintro; exact Herr.1

/-- **The right to commit a write of an owned key**: its holder. -/
theorem lwRight (γ : KMNames) (ℓ : LeaseLedger) (γo : LeasingNames) (lkv : Loc) (k : GoString) (n : Nat)
    (K : GoString → Bool) (F : GoString → Option LeaseVal) (o : OpFull) (top : TxnOp) (hw : lwWrite k o top)
    (hpfx : ℓ.pfx = lwPfx) (hk : LeasingDataKey lwPfx k) :
    letI := etcdModelOfKV (GF := GF) γ
    lkvCommits (GF := GF) lkv (ledgerRight ℓ lwTxn) ∗ leaseHolder ℓ k n ⊢
      commitRight lkv γo lwPfx K F (lwBuild o) (leaseHolders ℓ [(k, n)])
        (fun r s => leaseHeld ℓ [(k, n)] (txnWrote (runOps r s [top]).2) r) := by
  letI := etcdModelOfKV (GF := GF) γ
  have h1 : (lwBuild o).thenOps = some [top] := by simp [LTxnBuild.thenOps, lwBuild, (lwWrite_op hw).1]
  have h2 : (lwBuild o).elseOps = some [] := by simp [LTxnBuild.elseOps, lwBuild]
  have h := commitRight_ledger (GF := GF) lkv γo ℓ lwTxn K F (lwBuild o) [(k, n)] h1 h2 (by
    intro t ht
    rw [hpfx] at ht ⊢
    obtain ⟨h3, h4⟩ := lwBuild_server hw hk ht
    exact ⟨h3, fun k' _ hn => h4 k' (by simpa using hn)⟩)
  rw [hpfx] at h
  simp only [lwBuild_run] at h
  refine Entails.trans ?_ h
  iintro ⟨#H, Hh⟩
  iframe H
  unfold leaseHolders
  iapply (BigSepL.bigSepL_cons).2
  iframe Hh
  iapply BigSepL.bigSepL_nil.2; iempintro

/-- **A committed write of an owned key** keeps what the owner has, at the revision of the write. -/
theorem lwOwns_commit (γ : KMNames) (ℓ : LeaseLedger) (γo : LeasingNames) (k : GoString) (n : Nat)
    (F F' : GoString → Option LeaseVal) (o : OpFull) (top : TxnOp) (resp : Loc) (err : GoInterface)
    (hw : lwWrite k o top) (hpfx : ℓ.pfx = lwPfx) (hin : k ∈ γo.keys) (hn : n < 2 ^ 63)
    (hF : ∀ w, F k = some w → lwVal w ∧ sint.Z w.hm.revision = (n : Int)) :
    letI := etcdModelOfKV (GF := GF) γ
    kmInvR (GF := GF) γ (leaseR ℓ) ∗ tokExact lwPfx k (F k) ∗ etcdReached (W64 (n : Int)) ∗
      leasingToks γo (lwOnly k) F' ∗
      commitOutcome γo lwPfx (lwOnly k) F F' (W64 (n : Int)) (lwBuild o) (leaseHolders ℓ [(k, n)])
        (fun r s => leaseHeld ℓ [(k, n)] (txnWrote (runOps r s [top]).2) r) resp err ⊢
      |={⊤}=> (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ ∃ n' : Nat, leaseHolder ℓ k n' ∗ lwOwns γo k n') := by
  letI := etcdModelOfKV (GF := GF) γ
  have hzn : sint.Z (W64 (n : Int)) = n := by word
  obtain ⟨hop, hokey, hoe, hot, -, -⟩ := lwWrite_op hw
  have h1 : (lwBuild o).thenOps = some [top] := by simp [LTxnBuild.thenOps, lwBuild, hop]
  have h2 : (lwBuild o).elseOps = some [] := by simp [LTxnBuild.elseOps, lwBuild]
  iintro ⟨#Hinv, #Hex, #Hre, Htok, Hout⟩
  iunfold commitOutcome at Hout
  icases Hout with (⟨%H, -, HI⟩ | ⟨%tops, %eops, %Ht, Hout⟩)
  · -- answered by the cache
    obtain ⟨Herr, -, rfl⟩ := H
    iunfold leaseHolders at HI
    icases (BigSepL.bigSepL_cons).1 $$ HI with ⟨Hh, -⟩
    imodintro
    iright
    isplitl []
    · ipureintro; exact Herr
    iexists n
    iframe Hh
    unfold lwOwns
    iexists F'
    iframe Htok
    iframe #
    ipureintro; exact ⟨hn, hF⟩
  obtain ⟨ht1, ht2⟩ := Ht
  obtain rfl := Option.some.inj (h1.symm.trans ht1)
  obtain rfl := Option.some.inj (h2.symm.trans ht2)
  iunfold serverOutcome at Hout
  icases Hout with (%H | ⟨%Herr, %r, %s, %hm, -, #Hrd, %Hr, #Hst, %Hm, HQ⟩)
  · imodintro; ileft; ipureintro; exact H.1
  simp only [lwBuild_run, ↓reduceIte]
  rw [lwBuild_run] at Hm
  simp only [↓reduceIte] at Hm
  obtain ⟨Hlo, Hr0, Hrmax, Hwf⟩ := Hr
  obtain ⟨Hmr, Hwr⟩ := Hm
  obtain ⟨Htk, Hgd⟩ := Hwr k hin (by simp [lwOnly])
  have hos : (lwBuild o).thenOs = [o] := rfl
  rw [hos] at Htk Hgd
  iunfold leaseHeld at HQ
  icases (BigSepL.bigSepL_cons).1 $$ HQ with ⟨HQ, -⟩
  -- the state after the transaction, at `r`
  ihave #Hsr : iprop(□ etcdState r [] (if txnWrote (runOps r s [top]).2 = true then (runOps r s [top]).1 else s)) $$ []
  · iunfold txnStates at Hst
    cases hwr : txnWrote (runOps r s [top]).2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iexact Hst
    · simp only [↓reduceIte]
      icases Hst with ⟨-, #H⟩
      iexact H
  -- the holder at `r`, and the key quiet since the entry's revision
  ihave HQ' : iprop(|={⊤}=> (leaseHolder ℓ k (sint.Z r).toNat ∗
      leaseQuiet lwPfx k (W64 (n : Int)) (r - W64 1) ∗
      ⌜(n : Int) ≤ sint.Z r ∧ (txnWrote (runOps r s [top]).2 = true → (n : Int) < sint.Z r)⌝)) $$ [HQ]
  · cases hwr : txnWrote (runOps r s [top]).2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases HQ with ⟨Hh, #Hq, %Hle⟩
      imod leaseHolder_advance γ ℓ k n r s Hle $$ [$Hinv $Hh Hsr] with ⟨Hh, -⟩
      · iexact Hsr
      imodintro
      iframe Hh
      isplitl []
      · rw [← hpfx]
        iapply leaseQuiet_mono ℓ.pfx k (W64 (n : Int)) r (W64 (n : Int)) (r - W64 1) (Int.le_refl _) (by word) $$ Hq
      ipureintro; exact ⟨Hle, fun h => by cases h⟩
    · simp only [↓reduceIte]
      icases HQ with ⟨Hh, #Hq, %Hlt⟩
      imodintro
      iframe Hh
      rw [hpfx]
      iframe Hq
      ipureintro; exact ⟨by omega, fun _ => Hlt⟩
  imod HQ' with ⟨Hh, #Hq, %Hnr⟩
  have hwn : ∀ w, F k = some w → sint.Z w.hm.revision ≤ sint.Z r ∧
      (txnWrote (runOps r s [top]).2 = true → sint.Z w.hm.revision < sint.Z r) := by
    intro w hwv
    rw [(hF w hwv).2]; exact Hnr
  have hrr : W64 (((sint.Z r).toNat : Nat) : Int) = r := by word
  have hkk : k ≠ lwPfx ++ k := fun h => by
    have h := congrArg List.length h
    rw [List.length_append] at h
    have h2 : lwPfx.length = 3 := rfl
    omega
  -- the token followed the write
  ihave #Hex' := tokExact_commit lwPfx k (F k) (F' k) hm r s [o] [top] Hmr Hr0 Hwf (by simp [hop]) Htk Hgd (by
      intro w hwv
      rcases hw with ⟨v, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · right
        have hl : (w.kv.map EtcdKv.lease).getD (W64 0) = W64 0 := by
          cases hkv : w.kv with
          | none => rfl
          | some c => simpa using ((hF w hwv).1 c hkv).1
        rw [hl]
        exact Or.inr ⟨by simp [op_simps], by simp [op_simps], by simp [op_simps], by simp [op_simps], by simp⟩
      · left
        intro o' ho' _
        simp only [List.mem_singleton] at ho'
        subst ho'
        simp [op_simps])
    (by
      intro o' ho' htc
      simp only [List.mem_singleton] at ho'
      subst ho'
      exfalso
      unfold opTouches at htc
      rcases htc with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩
      · rw [hokey] at h; exact hkk h
      · rw [hokey] at h; exact hkk h
      · exact h hoe) hwn $$ [Hst]
  · iframe Hex Hst
    iintro %w %hwv
    rw [show w.hm.revision = W64 (n : Int) by have := (hF w hwv).2; word]
    iexact Hq
  imodintro
  iright
  isplitl []
  · ipureintro; exact Herr
  iexists (sint.Z r).toNat
  iframe Hh
  unfold lwOwns
  iexists F'
  rw [hrr]
  iframe Htok
  iframe #
  ipureintro
  refine ⟨by word, fun w' hw' => ?_⟩
  rcases Htk with h | ⟨w, hwv, h⟩
  · rw [h] at hw'; cases hw'
  rw [h] at hw'
  obtain rfl := Option.some.inj hw'
  have hrz : (((sint.Z r).toNat : Nat) : Int) = sint.Z r := by omega
  rw [hrz]
  simp only [LeaseVal.ops, List.foldl_cons, List.foldl_nil, LeaseVal.op]
  rcases hw with ⟨v, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have ht : opTouches k (opPutModel k v []) := Or.inl ⟨by simp [op_simps], by simp [op_simps]⟩
    have ht2 : (opPutModel k v []).t = W64 2 := by simp [op_simps]
    simp only [ht, ht2, ↓reduceIte]
    have hlt := (hwn w hwv).2 (by simp [runOps, applyTxnOp, txnWrote, TxnOpResult.wrote])
    rw [← Hmr] at hlt Hr0
    have := lwVal_upd (hF w hwv).1 hm k (opPutModel k v []).val Hr0 hlt
    exact ⟨this.1, by rw [this.2, Hmr]⟩
  · have ht : opTouches k (opDeleteModel k []) :=
      Or.inr (Or.inl ⟨by simp [op_simps], by simp [op_simps], by simp [op_simps]⟩)
    have ht2 : (opDeleteModel k []).t ≠ W64 2 := by simp [op_simps]
    simp only [ht, ht2, ↓reduceIte]
    have hle := (hwn w hwv).1
    rw [← Hmr] at hle
    have := lwVal_del (w := w) hm hle
    exact ⟨this.1, by rw [this.2, Hmr]⟩

/-! ## The other client -/

/-- **A put by the client that has no entry of the key** is free of every tracked key, so anybody's. -/
theorem lwOther_sends (γ : KMNames) (ℓ : LeaseLedger) (γ2 : LeasingNames) (lkv : Loc) (k v : GoString)
    (F : GoString → Option LeaseVal) (hpfx : ℓ.pfx = lwPfx) (hk : LeasingDataKey lwPfx k)
    (hks : ∀ k' ∈ ℓ.keys, LeasingDataKey lwPfx k') (hin : k ∈ γ2.keys) (hF : F k = none) :
    letI := etcdModelOfKV (GF := GF) γ
    lkvCommits (GF := GF) lkv (ledgerRight ℓ lwTxn) ⊢
      lkvSends lkv (keyWrites lwPfx k (.put k v (W64 0)) (tokGuard γ2 (lwOnly k) F)) := by
  letI := etcdModelOfKV (GF := GF) γ
  have hw : lwWrite k (opPutModel k v []) (.put k v (W64 0)) := Or.inl ⟨v, rfl, rfl⟩
  apply lkvSends_ledger lkv ℓ lwTxn
  · intro t ht
    exact ht.leasing (lwWrite_op hw).2.2.2.2.1 ⟨k, _, _, hk, hw, rfl⟩
  · intro t ht k' hk'
    rw [hpfx]
    exact keyWrites_free (hks k' hk') (fun hne => (lwWrite_op hw).2.2.2.2.2 k' hne.symm)
      (fun g he hg => by subst he; exact tokGuard_none hin (by simp [lwOnly]) hF g hg) ht

end owns

end etcd_dist_client
end EtcdGrove
end Perennial
