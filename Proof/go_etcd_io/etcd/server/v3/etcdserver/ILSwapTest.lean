/- Lean-first (no Rocq counterpart).

**I-L, v6.1's first test for the backend track: commit, then a snapshot swap, then a detached timer**
(`robust-plan-v6.1.md`, "Sequence, size and polarity": exact registered image, old-writer exclusion, positive replay
initialization; and its hkWC test: a staged lease claim and both unlock paths). A side module (defs tier, imported by
nothing): it composes the existing I-L pieces (`ILAgree.lean`, `SrvLink.lean`, mvcc's `mvccImage_commitE.law`, the
backend's session model) along the scenario, at the counter names the fold (ledger 7d3045a2cb2) puts in `ApplyPhys.ls`
(here an explicit `γls` per backend: the old backend's `γo`, the new one's `γn`).

- **Exact registered image** (`ilTest_kv_exact`, `ilTest_image_exact`, `ilTest_hook_exact`): at a commit of the
  current backend, the lock side's prefix `A` (`srvPr`'s, whose length is the lock's half of the counter) ends in the
  link's `[eff, p]` (the other half, in `ilLk`); the KV link's prefix does too (`ixLinkAt`), and its identity rows make
  the two KV models one; the store invariant's half of the mirror then pins mvcc's *actual* log to `kvModel A`, and
  `mvccImage_commitE.law` (at any mask holding `mvccN`, with the actual state and the backend's share) gives the
  committed data as the image of exactly that log. At the hook (`commitOk s m`) the same rows carry `A`'s image to the
  committed prefix `B` ending at the stored index `m`, with `kvModel A = kvModel B`: the image is at `m`, exact. No
  `mvccStLb` (a lower bound) is read.
- **Replay initialization** (`ilTest_swap_init`): at the swap's state `⟨0, idx, idx, false⟩` (`SnapApplyWalk.lean`'s
  `s'`: `eff = p` = the snapshot's index), a fresh counter at the recovered prefix `A` (`ai0 + |A| = idx`) gives the new
  lock's `srvPr` (from the received image's `restImg A`) and the new link's `ilLk`, with no identity row owed.
- **Old-writer exclusion** (`ilTest_new_excl`, `ilTest_commit_swap_timer`): the new counter's two halves are the new
  lock's and the new link's, so no third holder (the old backend's detached timer or its `Close`, holding only the old
  lock's `srvPr` at `γo`) can raise it or take a commit certificate from the new link.
- **hkWC** (`ilTest_hkWC_claim`): a staged lease claim (an open-value key, `P.ok`) put outside the hook's window keeps
  `sessWf` and `hkWC`; `Unlock`'s write-back keeps the readers at the committed hook keys (`hkRd`) and empties the
  buffer, and a commit after it keeps both.

Each definition's invariant: **I-L** (no new definition). -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CommitSaveL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaSnapProto
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-! ### hkWC: a staged lease claim, then `Unlock`'s write-back, then a commit -/

section hk
open backend
variable [GooseExts]

/-- **A staged lease claim and both unlock paths keep the committed hook keys** (v6.1's hkWC test): out of the hook's
window, a put of an open-value hook key (the lease-primary claim, `P.ok`) keeps `sessWf` and `hkWC` (the claim's
staged value is excluded from `hkWC`); `Unlock`'s write-back keeps the readers at the committed hook keys (`hkRd`) and
leaves no buffered hook key (`hkWC`); and `Unlock`'s commit after the write-back keeps both. -/
theorem ilTest_hkWC_claim {P : BParams} {st : BSess} {bi : BucketInfo} {kb vb : GoString} {seq : Bool}
    (hP : P.Wf) (hst : sessWf P st) (hw : st.cnt.hw = false) (hb : P.has bi)
    (hok : P.ok bi.name kb = true)
    (hW : seq = true → ∀ e ∈ bkOf st.W.bks bi.id, strLt e.1 kb)
    (hp : sint.Z st.pend + 1 < 2 ^ 58)
    (hSB : P.SB bi.name = true → ∀ kc vc, (bktOf st.C bi.name).lookup kc = some vc → strLt kc kb)
    (hRd : hkRd P st) :
    sessWf P (st.put bi kb vb seq) ∧ hkWC P (st.put bi kb vb seq) ∧
      hkRd P (wbSt P (st.put bi kb vb seq)) ∧ hkWC P (wbSt P (st.put bi kb vb seq)) ∧
      ∀ (C' : Data) (tx' : Loc) (cnt' : BCnt),
        hkRd P (backend.commitSt (wbSt P (st.put bi kb vb seq)) C' tx' cnt') ∧
          hkWC P (backend.commitSt (wbSt P (st.put bi kb vb seq)) C' tx' cnt') := by
  have h1 : sessWf P (st.put bi kb vb seq) :=
    sessWf_put hP hst hb hW hp hSB (fun _ hno => by rw [hok] at hno; cases hno)
  have hw1 : (st.put bi kb vb seq).cnt.hw = false := hw
  have h2 : hkWC P (st.put bi kb vb seq) := hkWC_of_sessWf h1 hw1
  have hRd1 : hkRd P (st.put bi kb vb seq) := hRd
  have hwbW : ∀ (st' : BSess), hkWC P (wbSt P st') := by
    intro st' n k _ _ i _ v hv
    rw [wbSt_W, bkOf_writebackW] at hv
    simp [lastVal] at hv
  refine ⟨h1, h2, hkRd_writeback hRd1 h2, hwbW _, fun C' tx' cnt' => ⟨hkRd_commitSt P _ C' tx' cnt', ?_⟩⟩
  intro n k _ _ i _ v hv
  rw [commitSt_W, wbSt_W, bkOf_writebackW] at hv
  simp [lastVal] at hv

end hk

/-! ### The exact image, the swap's initialization and the old writer's exclusion -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

open mvcc.api

/-- **The lock side's prefix is in the link's window**: the lock's half of the counter at `|A|` and the link's
`ilLk` (nothing in flight) put `A`'s end in `[eff, p]`. -/
theorem ilTest_lk_range (γr : ReadNames) (k0 : Nat) (γls : GName) (s : ApplyState) (A : List EntryModel)
    (hpd : s.pending = false) :
    monoNatAuthOwn (GF := GF) γls (1 : Qp).half A.length ∗ ilLk γr k0 γls s ⊢
      monoNatAuthOwn γls (1 : Qp).half A.length ∗ ilLk γr k0 γls s ∗
        ⌜uint.Z s.eff ≤ uint.Z γr.raft.ai0 + A.length ∧ uint.Z γr.raft.ai0 + A.length ≤ uint.Z s.p⌝ := by
  iintro ⟨HnA, Hl⟩
  iunfold ilLk at Hl
  icases Hl with ⟨%n, Hn, %hlk, #Hrows, #Hrp⟩
  icases monoNatAuthOwn_agree γls _ _ _ _ $$ Hn HnA with %hag
  have hnA := hag.2
  subst hnA
  have hlk0 := hlk
  rw [ilBound_closed hpd] at hlk
  iframe HnA
  isplitl [Hn]
  · iunfold ilLk
    iexists A.length
    iframe Hn Hrows Hrp
    ipureintro; exact hlk0
  ipureintro; exact hlk.2

/-- **The KV mirror is at the lock side's prefix, exactly** (at a commit of the current backend: nothing in flight):
the KV link's prefix `A'` and the lock side's `A` both end in `[eff, p]`, so the link's identity rows make their KV
models one (`idRows_agree`); the store invariant's half of the mirror agrees with the link's eighth. -/
theorem ilTest_kv_exact (γ : SrvRaft) (γr : ReadNames) (nm : SrvLate) (k0 : Nat) (γls : GName) (s : ApplyState)
    (A : List EntryModel) (vl : mvcc.Log × Option (List mvcc.Change)) (hpd : s.pending = false)
    (hnm : γr.raft = lateRN γ nm) :
    srvRLogLb (GF := GF) γr.raft A ∗ monoNatAuthOwn γls (1 : Qp).half A.length ∗ ilLk γr k0 γls s ∗
      ixLinkAt γ nm s ∗ ghostVar nm.γs.st (1 : Qp).half vl ⊢
    monoNatAuthOwn γls (1 : Qp).half A.length ∗ ilLk γr k0 γls s ∗ ixLinkAt γ nm s ∗
      ghostVar nm.γs.st (1 : Qp).half vl ∗ ⌜vl.1 = kvModel nm.γk A⌝ := by
  iintro ⟨#HA, HnA, Hl, Hix, Hv⟩
  icases ilTest_lk_range γr k0 γls s A hpd $$ [$HnA $Hl] with ⟨HnA, Hl, %hA⟩
  have hai : γr.raft.ai0 = nm.ai0 := by rw [hnm]
  rw [hai] at hA
  ihave #HA2 : srvRLogLb (GF := GF) (lateRN γ nm) A $$ [HA]
  · rw [← hnm]; iexact HA
  iunfold ixLinkAt at Hix
  icases Hix with ⟨%pd, %A', Hm, #HA', Hc, %Hok, #Hid, Hb⟩
  icombine Hv Hm gives %Heq
  obtain ⟨_, hv⟩ := Heq
  have hA' : uint.Z s.eff ≤ uint.Z nm.ai0 + A'.length ∧ uint.Z nm.ai0 + A'.length ≤ uint.Z s.p := by
    unfold ixLinkOk at Hok
    rcases Hok with h | ⟨h, _⟩
    · exact h
    · rw [hpd] at h; cases h
  ihave %hkv := idRows_agree γ nm (uint.Z s.eff) (uint.Z s.p) A A' hA hA' $$ [Hid HA2 HA']
  · iframe Hid HA2 HA'
  iframe HnA Hl
  isplitl [Hm Hc Hb]
  · iunfold ixLinkAt
    iexists pd, A'
    iframe Hm HA' Hc Hid Hb
    ipureintro; exact Hok
  isplitl [Hv]
  · iexact Hv
  ipureintro
  rw [hv]; exact hkv.symm

/-- **The exact registered image at a commit of the current backend** (v6.1: `mvccImage_commitE.law` at a mask
holding `mvccN`, with the actual state and the backend's share): with the store invariant's state `σ` and its half of
the mirror (what opening `kvsN` gives), the lock's resource and share, the commit's views, and the agreement's two
halves, the committed data `S` is the image of `kvModel A`, the KV model of the lock side's prefix, exactly. -/
theorem ilTest_image_exact (HcE : mvccImage_commitE.law (GF := GF)) (E : CoPset) (hE : (↑mvccN : CoPset) ⊆ E)
    (kv : GoInterface) (γm : MvccName) (σ : MvccState) (q : Qp) (bk : mvcc.KBReal) (Pk : IProp GF)
    (S : backend.Data) (X : backend.VData)
    (γ : SrvRaft) (γr : ReadNames) (nm : SrvLate) (k0 : Nat) (γls : GName) (s : ApplyState) (A : List EntryModel)
    (hpd : s.pending = false) (hnm : γr.raft = lateRN γ nm) :
    isMvcc kv γm ∗ mvccState γm σ ∗ ghostVar nm.γs.st (1 : Qp).half (σ.log, σ.pending) ∗
      mvccBackend γm q (etcdStorage bk) Pk ∗ mvccW bk.gx ∗
      backend.viewAtD bk.γB bk.P (backend.sData bk.P S) X ∗ backend.dlsOwn bk.γB X ∗
      backend.fkdOwn bk.γB (backend.fkVals S) ∗
      srvRLogLb γr.raft A ∗ monoNatAuthOwn γls (1 : Qp).half A.length ∗ ilLk γr k0 γls s ∗ ixLinkAt γ nm s ={E}=∗
    mvccState γm σ ∗ ghostVar nm.γs.st (1 : Qp).half (σ.log, σ.pending) ∗
      mvccBackend γm q (etcdStorage bk) Pk ∗ mvccW bk.gx ∗
      backend.viewAtD bk.γB bk.P (backend.sData bk.P S) X ∗ backend.dlsOwn bk.γB X ∗
      backend.fkdOwn bk.γB (backend.fkVals S) ∗
      monoNatAuthOwn γls (1 : Qp).half A.length ∗ ilLk γr k0 γls s ∗ ixLinkAt γ nm s ∗
      ⌜σ.pending = none⌝ ∗ ∃ u : Bool, □ mvccImage S (kvModel nm.γk A) σ.crev u := by
  iintro ⟨Hmv, Hst, Hv, HB, HW, Hview, Hdl, Hfk, #HA, HnA, Hl, Hix⟩
  icases ilTest_kv_exact γ γr nm k0 γls s A (σ.log, σ.pending) hpd hnm $$ [$HA $HnA $Hl $Hix $Hv] with
    ⟨HnA, Hl, Hix, Hv, %hlog⟩
  imod HcE E kv γm σ q bk Pk S X hE $$ [$Hmv $Hst $HB $HW $Hview $Hdl $Hfk] with
    ⟨Hst, HB, HW, Hview, Hdl, Hfk, %hpn, #-, %u, #Himg⟩
  imodintro
  iframe Hst Hv HB HW Hview Hdl Hfk HnA Hl Hix
  isplitr
  · ipureintro; exact hpn
  iexists u
  have hlog' : σ.log = kvModel nm.γk A := hlog
  rw [← hlog']
  iexact Himg

/-- **At the hook, the image moves to the stored index exactly** (`il_commit` with the KV rows): a commit storing `m`
(`commitOk s m`, nothing in flight) finds the committed prefix `B` ending at `m`, the lock side's view as its
`restImg`, and `B`'s KV model the lock side's prefix's (the link's identity rows over `[eff, p]`). With
`ilTest_image_exact` at the write point (the lock, so the counter and `A`, unchanged in between), the committed data is
the image of `kvModel B`: the certificate at the stored index, exact. -/
theorem ilTest_hook_exact (γ : SrvRaft) (γr : ReadNames) (nm : SrvLate) (k0 : Nat) (γls : GName) (s : ApplyState)
    (A : List EntryModel) (m : w64) (v : GMap GoString backend.BktData) (hpd : s.pending = false)
    (hok : commitOk s m) (hrA : restImg γr k0 A v) (hnm : γr.raft = lateRN γ nm) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvRLogLb γr.raft A ∗ monoNatAuthOwn γls (1 : Qp).half A.length ∗
      ilLk γr k0 γls s ∗ ixLinkAt γ nm s ⊢
    srvPr γr k0 γls v ∗ ilLk γr k0 γls s ∗ ixLinkAt γ nm s ∗
      ∃ B : List EntryModel, srvRLogLb γr.raft B ∗
        ⌜uint.Z m = uint.Z γr.raft.ai0 + B.length ∧ restImg γr k0 B v ∧ kvModel nm.γk A = kvModel nm.γk B⌝ := by
  iintro ⟨#Hinv, #HA, HnA, Hl, Hix⟩
  icases ilTest_lk_range γr k0 γls s A hpd $$ [$HnA $Hl] with ⟨HnA, Hl, %hA⟩
  ihave Hpr : srvPr (GF := GF) γr k0 γls v $$ [HnA]
  · iunfold srvPr
    iexists A
    iframe HA HnA
    ipureintro; exact hrA
  icases il_commit γr k0 γls s m hpd hok v $$ [$Hinv $Hpr $Hl] with ⟨Hpr, Hl, %B, #HB, %hB⟩
  have hai : γr.raft.ai0 = nm.ai0 := by rw [hnm]
  have hA2 := hA
  rw [hai] at hA2
  unfold commitOk at hok
  have hB2 : uint.Z s.eff ≤ uint.Z nm.ai0 + B.length ∧ uint.Z nm.ai0 + B.length ≤ uint.Z s.p := by
    rw [← hai]; omega
  ihave #HA2 : srvRLogLb (GF := GF) (lateRN γ nm) A $$ [HA]
  · rw [← hnm]; iexact HA
  ihave #HB2 : srvRLogLb (GF := GF) (lateRN γ nm) B $$ [HB]
  · rw [← hnm]; iexact HB
  iunfold ixLinkAt at Hix
  icases Hix with ⟨%pd, %A', Hm, #HA', Hc, %Hok, #Hid, Hb⟩
  ihave %hkv := idRows_agree γ nm (uint.Z s.eff) (uint.Z s.p) A B hA2 hB2 $$ [Hid HA2 HB2]
  · iframe Hid HA2 HB2
  iframe Hpr Hl
  isplitl [Hm Hc Hb]
  · iunfold ixLinkAt
    iexists pd, A'
    iframe Hm HA' Hc Hid Hb
    ipureintro; exact Hok
  iexists B
  iframe HB
  ipureintro; exact ⟨hB.1, hB.2, hkv⟩

/-- **The swap initializes the new backend's agreement at the recovered prefix** (positive replay initialization):
at the swap's state `⟨0, idx, idx, false⟩` (the snapshot's index `idx`, `SnapApplyWalk.lean`'s `s'`), a fresh counter
at the recovered committed prefix `A` (`ai0 + |A| = idx`) gives the new lock's `srvPr` (the received image's
`restImg A`) and the new link's `ilLk` (the rows of `(idx, idx]`: none owed). -/
theorem ilTest_swap_init (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (idx : w64)
    (v : GMap GoString backend.BktData)
    (hidx : uint.Z idx = uint.Z γr.raft.ai0 + A.length) (himg : restImg γr k0 A v) :
    srvRLogLb (GF := GF) γr.raft A ⊢ |==> ∃ γn : GName,
      srvPr γr k0 γn v ∗ ilLk γr k0 γn ⟨W64 0, idx, idx, false⟩ := by
  iintro #HA
  imod mono_nat_own_alloc (GF := GF) A.length with ⟨%γn, Hn, -⟩
  have hsplit := (monoNatAuthOwn_fractional (GF := GF) γn A.length).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hsplit
  icases hsplit.1 $$ Hn with ⟨Hn1, Hn2⟩
  imodintro
  iexists γn
  isplitl [Hn1]
  · iunfold srvPr
    iexists A
    iframe HA Hn1
    ipureintro; exact himg
  iunfold ilLk
  iexists A.length
  iframe Hn2
  isplitr
  · ipureintro
    unfold ilBound
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  isplitr
  · iapply ilRows_at
  iunfold ilReach
  iexists A
  iframe HA
  ipureintro; exact hidx

/-- **No third holder of a backend's counter** (old-writer exclusion): the new lock's `srvPr` and the new link's `ilLk`
hold the new counter's two halves, so no other resource (an old backend's detached timer or `Close`, which hold only
the old lock's `srvPr` at the old counter) holds any part of it: it can neither raise the counter (`il_write` needs a
half) nor take a commit certificate from the new link (`il_commit` needs a half). -/
theorem ilTest_new_excl (γr : ReadNames) (k0 : Nat) (γn : GName) (s : ApplyState)
    (v : GMap GoString backend.BktData) (q : Qp) (k : Nat) :
    srvPr (GF := GF) γr k0 γn v ∗ ilLk γr k0 γn s ∗ monoNatAuthOwn γn q k ⊢ False := by
  iintro ⟨Hpr, Hl, Hx⟩
  iunfold srvPr at Hpr
  icases Hpr with ⟨%A, -, HnA, -⟩
  iunfold ilLk at Hl
  icases Hl with ⟨%n, Hn, -⟩
  icases monoNatAuthOwn_agree γn _ _ _ _ $$ Hn HnA with %hag
  have hnA := hag.2
  subst hnA
  have hf := (monoNatAuthOwn_fractional (GF := GF) γn A.length).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hf
  ihave Hh := hf.2 $$ [Hn HnA]
  · iframe Hn HnA
  icases monoNatAuthOwn_agree γn _ _ _ _ $$ Hh Hx with %hq
  exfalso
  have : (1 : Rat) + q.val ≤ 1 := hq.1
  have := q.property
  grind

/-- **The scenario: commit, then the snapshot's swap, then a detached timer** (v6.1's first test for the backend
track). The old backend's commit storing `m` finds its certificate at `m` (`il_commit`); at the swap the old link's
half of the old counter is dropped (here: not passed on; the old lock keeps its `srvPr` at `γo`, frozen, as nothing can
raise a counter whose other half is gone) and the new backend's agreement is the one `ilTest_swap_init` allocates at the
recovered prefix; the new backend's first commit (its timer, before or after `KV.Restore`, storing `idx`) finds its
certificate at `idx`; and no holder of the old lock's `srvPr` holds anything of the new counter (`ilTest_new_excl`). -/
theorem ilTest_commit_swap_timer (γr : ReadNames) (k0 : Nat) (γo γn : GName) (s : ApplyState) (m idx : w64)
    (v vn : GMap GoString backend.BktData) (hpd : s.pending = false) (hok : commitOk s m) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvPr γr k0 γo v ∗ ilLk γr k0 γo s ∗
      srvPr γr k0 γn vn ∗ ilLk γr k0 γn ⟨W64 0, idx, idx, false⟩ ⊢
      (∃ B : List EntryModel, srvRLogLb γr.raft B ∗ ⌜uint.Z m = uint.Z γr.raft.ai0 + B.length ∧ restImg γr k0 B v⌝) ∗
      srvPr γr k0 γo v ∗ srvPr γr k0 γn vn ∗ ilLk γr k0 γn ⟨W64 0, idx, idx, false⟩ ∗
      (∃ B : List EntryModel, srvRLogLb γr.raft B ∗
        ⌜uint.Z idx = uint.Z γr.raft.ai0 + B.length ∧ restImg γr k0 B vn⌝) ∗
      □ (∀ (q : Qp) (k : Nat), srvPr γr k0 γn vn -∗ ilLk γr k0 γn ⟨W64 0, idx, idx, false⟩ -∗
          monoNatAuthOwn γn q k -∗ False) := by
  iintro ⟨#Hinv, Hpr, Hl, Hprn, Hln⟩
  -- the old backend's commit; its link half is then dropped at the swap
  icases il_commit γr k0 γo s m hpd hok v $$ [$Hinv $Hpr $Hl] with ⟨Hpr, -, Hc⟩
  -- the new backend's first commit, storing `idx`
  icases il_commit γr k0 γn ⟨W64 0, idx, idx, false⟩ idx rfl ⟨Int.le_refl _, Int.le_refl _⟩ vn
    $$ [$Hinv $Hprn $Hln] with ⟨Hprn, Hln, Hcn⟩
  iframe Hc Hpr Hprn Hln Hcn
  imodintro
  iintro %q %k Hp Hl Hx
  iapply ilTest_new_excl γr k0 γn _ vn q k $$ [$Hp $Hl $Hx]

end defs

end EtcdGrove
end Perennial
