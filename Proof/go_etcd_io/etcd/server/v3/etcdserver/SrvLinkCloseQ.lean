/- Lean-first. Defs tier. **`SrvLinkClose`'s steps at any fraction `q` of `γ.cur`** (codex-1 #92 7689301274, the
agreement-only ordinary batch): `skip_done_srvQ`, `closeId_srvQ`, the same proofs over `skip_doneRQ`/`writes_doneRQ`
(`ApplyThreadQ`). `srvNxT_entry_at`/`srvNxT_entry` and `hookClose_srv` (its channel holding only the state half since option (a))
likewise. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkClose
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyThreadQ

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `skip_done_srv` at any fraction `q`. -/
theorem skip_done_srvQ (q : Qp) (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (srvLink γr.raft.raft γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ applyThreadQ γ q s ={⊤}=∗ applyThreadQ γ q { s with p := i } := by
  iintro #Hinv #Hp #Hlb Hst
  ihave Hw : iprop(□ (True : IProp GF) -∗ □ (True : IProp GF)) $$ []
  · iintro #H; iexact H
  have hi' : uint.Z i = uint.Z s.p + 1 := by subst hi; word
  iapply (skip_doneRQ (Rw := TRow.triv) γ q s i hp hi hlt (srvLink γr.raft.raft γw)
    iprop(srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]))
    (lkStep_srvLink_skipId γ γr.raft.raft γw _ s i hp hi'
      (fun nm => idRow_of_pub γw γr E A m i hlen hid nm)
      (by
        iintro ⟨⟨Hp, -⟩, HB⟩
        iunfold srvLatePub at Hp
        icases Hp with ⟨%nm, Hp, -⟩
        iapply srvLink_B_pub γr.raft.raft γw nm $$ [$Hp $HB])
      (lpAdv_id γw γ.ph γr E A m (uint.Z i) hlen.symm hcl))) $$ Hinv Hw [Hp Hlb] Hst
  iframe Hp Hlb

/-- `closeId_srv` at any fraction `q`. -/
theorem closeId_srvQ (q : Qp) (γ : ApplyNames) (s : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = true) (hk : uint.Z s.k = uint.Z s.p + 1)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z s.k)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (srvLink γr.raft.raft γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ unbumpWit γw -∗ applyThreadQ γ q s ={⊤}=∗
      applyThreadQ γ q { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗ unbumpWit γw := by
  iintro #Hinv #Hp #Hlb Hu Hst
  ihave #Ht : iprop(□ (True : IProp GF)) $$ []
  · imodintro; itrivial
  iapply (writes_doneRQ (Rw := TRow.triv) γ q s hp (srvLink γr.raft.raft γw)
    iprop(unbumpWit γw ∗ (srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]))) iprop(unbumpWit γw)
    (lkStep_srvLink_closeId γ γr.raft.raft γw _ s hk
      (fun nm => closeIdR_of_pub γw γr E A m s.k hlen hid nm)
      (lpAdv_id γw γ.ph γr E A m (uint.Z s.k) hlen.symm hcl))) $$ Hinv Ht [Hu] Hst
  iframe Hu Hp Hlb

/-- (2026-12-14, #92 7705547907) **The lease-primary close at the server's link**: `closeId_srvQ` with the claim slot
moved by the thread's `⅜` at the claim of `A ++ [m]` (`lpAdv_share`), given back. -/
theorem closeIdLP_srvQ (q : Qp) (γ : ApplyNames) (s : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = true) (hk : uint.Z s.k = uint.Z s.p + 1)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z s.k)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (srvLink γr.raft.raft γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ unbumpWit γw -∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (kvClaim γr.kv (A ++ [m])) -∗ applyThreadQ γ q s ={⊤}=∗
      applyThreadQ γ q { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗ unbumpWit γw ∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (kvClaim γr.kv (A ++ [m])) := by
  iintro #Hinv #Hp #Hlb Hu Hck Hst
  ihave #Ht : iprop(□ (True : IProp GF)) $$ []
  · imodintro; itrivial
  have hL : iprop(unbumpWit γw ∗ (srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]) ∗
        dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (kvClaim γr.kv (A ++ [m]))) ∗
        (srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]))) ∗ consLk γ (srvLink γr.raft.raft γw) s ⊢
      |==> (iprop(unbumpWit γw ∗ (srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]) ∗
        dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (kvClaim γr.kv (A ++ [m])))) ∗
        consLk γ (srvLink γr.raft.raft γw) { k := s.k, p := s.k, eff := s.k, pending := false }) := by
    iintro H
    imod (lkStep_srvLink_closeIdK γ γr.raft.raft γw _ _ s hk
      (fun nm => closeIdR_of_pub γw γr E A m s.k hlen hid nm)
      (lpAdv_share γw γ.ph γr E (A ++ [m]) apply.claimFrac38 (uint.Z s.k)
        (by simp only [List.length_append, List.length_singleton]; push_cast; omega))) $$ H with ⟨Hu, HR, HL⟩
    imodintro; iframe Hu HR HL
  imod (writes_doneRQ (Rw := TRow.triv) γ q s hp (srvLink γr.raft.raft γw) _ _ hL) $$ Hinv Ht [Hu Hck] Hst
    with ⟨Hst, Htok, Hu, -, -, Hck⟩
  · iframe Hu Hp Hlb Hck
  imodintro; iframe Hst Htok Hu Hck

/-- (2026-12-14) **A step of the protocol's link and in-flight resources that keeps the state** (inside `consInv`, at
the apply thread's state `s`). -/
theorem consInv_keepQ {Rw : TRow GF} (γ : ApplyNames) (q : Qp) (s : ApplyState) (Lk : TLink GF) (R R' : IProp GF)
    (hL : R ∗ consLk γ Lk s ∗ flightInv γ s ⊢ |==> (R' ∗ consLk γ Lk s ∗ flightInv γ s)) :
    inv applyN (consInv (GF := GF) γ Rw Lk) ⊢ R -∗ applyThreadQ γ q s ={⊤}=∗ applyThreadQ γ q s ∗ R' := by
  iintro #Hinv HR Hst
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_openQ (Lk := Lk) γ q $$ [$Hi $Hcu] with ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hm, Hw, %Hmk, %Hk0, %Hw0, Hrel, Hfzt⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  imod hL $$ [$HR $HL $Hrel] with ⟨HR', HL, Hrel⟩
  imod Hclose $$ [HL Hci Hr Hk Hs Hm Hw Hfzt Hrel] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l s s mi w (Int.le_refl _) s.eff s.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir HL
    ileft
    iunfold consInvAt
    iframe Hk Hs Hm Hw Hrel Hfzt
    ipureintro; exact ⟨Hmk, Hk0, Hw0⟩
  imodintro
  iframe HR'
  iunfold applyThreadQ
  iframe Hst Hcu

/-- `skip_done_srv` at `applyThreadOpt γ qo` (`skip_done_srvQ` at `qo.getD (1/2)`). -/
theorem skip_done_srvOpt (qo : Option Qp) (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (srvLink γr.raft.raft γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ applyThreadOpt γ qo s ={⊤}=∗ applyThreadOpt γ qo { s with p := i } := by
  simp only [applyThreadOpt_eq_Q]
  exact skip_done_srvQ (qo.getD (1 : Qp).half) γ s i γr γw E A m hp hi hlt hlen hid hcl

/-- `closeId_srv` at `applyThreadOpt γ qo` (`closeId_srvQ` at `qo.getD (1/2)`). -/
theorem closeId_srvOpt (qo : Option Qp) (γ : ApplyNames) (s : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = true) (hk : uint.Z s.k = uint.Z s.p + 1)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z s.k)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (srvLink γr.raft.raft γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ unbumpWit γw -∗ applyThreadOpt γ qo s ={⊤}=∗
      applyThreadOpt γ qo { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗ unbumpWit γw := by
  simp only [applyThreadOpt_eq_Q]
  exact closeId_srvQ (qo.getD (1 : Qp).half) γ s γr γw E A m hp hk hlen hid hcl

/-- `srvNxT_entry_at` at any fraction `q` (agreement-only `consInv_openQ`). -/
theorem srvNxT_entry_atQ (q : Qp) (γ : ApplyNames) (st : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1) (hi : m.index = st.p + 1)
    (hlt : uint.Z st.p < uint.Z m.index) (Lk : TLink GF)
    (hread : ∀ nm : SrvLate, latePub γw nm ∗ lendHalf γw false ∗ consLk γ Lk st ⊢
      lendHalf γw false ∗ consLk γ Lk st ∗ monoNatLbOwn nm.γp (uint.nat st.p)) :
    inv applyN (consInv (GF := GF) γ TRow.triv Lk) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ lendHalf γw false -∗ applyThreadQ γ q st ={⊤}=∗
      lendHalf γw false ∗ applyThreadQ γ q st ∗ srvNxT γr.raft.raft γw (kvModel γr.kv (A ++ [m])) := by
  have hn : uint.nat γr.raft.ai0 + (A ++ [m]).length - 1 = uint.nat st.p := by
    have hZ : uint.Z st.p = uint.Z γr.raft.ai0 + A.length := by rw [hi] at hlt hlen; word
    have e1 : ((uint.nat γr.raft.ai0 : Nat) : Int) = uint.Z γr.raft.ai0 := by word
    have e2 : ((uint.nat st.p : Nat) : Int) = uint.Z st.p := by word
    simp only [List.length_append, List.length_singleton]; omega
  iintro #Hinv #Hp #Hlb Hlh Hst
  iunfold srvLatePub at Hp
  icases Hp with ⟨%nm, #Hn, %Hf⟩
  obtain ⟨-, h2, h3, h4⟩ := Hf
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_openQ (Lk := Lk) γ q $$ [$Hi $Hcu] with
    ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hr, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hrest⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  icases hread nm $$ [$Hn $Hlh $HL] with ⟨Hlh, HL, #Hlbp⟩
  imod Hclose $$ [Hci Hr HL Hk Hs Hrest] with -
  · inext
    iapply consInv_close (Lk := Lk) γ l st st mi w (Int.le_refl _) st.eff st.p ⟨rfl, rfl⟩
    iframe Hci Hr Hir HL
    ileft
    iunfold consInvAt
    isplitl [Hk]
    · iexact Hk
    isplitl [Hs]
    · iexact Hs
    iexact Hrest
  imodintro
  iframe Hlh
  isplitl [Hst Hcu]
  · iunfold applyThreadQ; iframe Hst Hcu
  iunfold srvNxT
  iexists nm, A ++ [m]
  iframe Hn
  rw [h2, h3, h4, hn]
  iframe Hlb Hlbp
  ipureintro; rfl

/-- `srvNxT_entry` at any fraction `q`. -/
theorem srvNxT_entryQ (q : Qp) (γ : ApplyNames) (st : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1) (hi : m.index = st.p + 1)
    (hlt : uint.Z st.p < uint.Z m.index) :
    inv applyN (consInv (GF := GF) γ TRow.triv (srvLink γr.raft.raft γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ lendHalf γw false -∗ applyThreadQ γ q st ={⊤}=∗
      lendHalf γw false ∗ applyThreadQ γ q st ∗ srvNxT γr.raft.raft γw (kvModel γr.kv (A ++ [m])) := by
  exact srvNxT_entry_atQ q γ st γr γw E A m hlen hi hlt (srvLink γr.raft.raft γw)
    (srvLink_lb γ γr.raft.raft γw st)

/-- `hookClose_srv` at any fraction `q` (the channel holds only the state half: option (a)). -/
theorem hookClose_srvQ (q : Qp) (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    {c : apply.Chain} {rq : apply.IRRModel} {log : mvcc.Log} {lg : Bool} {T : List w64} {X : apply.Outcome → Prop}
    (hid : apply.closeOk c rq log lg T X log → kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (srvLink γr.raft.raft γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗
      (hookDone γ TM ∗ applyThreadQ γ q { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendHalf γw false ∗
        unbumpWit γw) -∗
      ∃ x : (srvApi.srvChan γ γw).X, (srvApi.srvChan (GF := GF) γ γw).I x ∗
        ((((srvApi.srvChan γ γw).I x ∗ ⌜apply.closeOk c rq log lg T X log⌝) ∨ ∃ pend,
          (srvApi.srvChan γ γw).O pend x ∗ ⌜apply.closeOk c rq log lg T X (mvcc.commitLog log pend)⌝) ={⊤}=∗
        batchLockInv γ TM ∗ (applyThreadQ γ q ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗
          ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendHalf γw false ∗ unbumpWit γw)) := by
  obtain ⟨-, hi, hlt, -, -⟩ := hpre
  have hk : uint.Z ({ st with k := m.index, pending := true } : ApplyState).k =
      uint.Z ({ st with k := m.index, pending := true } : ApplyState).p + 1 := by
    dsimp only; rw [hi] at hlt ⊢; word
  have hlen' : uint.Z γr.raft.ai0 + A.length + 1 =
      uint.Z ({ st with k := m.index, pending := true } : ApplyState).k := by dsimp only; omega
  iintro #Hinv #Hp #Hlb ⟨Hdone, Hst, Happ, Hrtm, Hbe, Hl, Hu⟩
  iunfold hookDone at Hdone
  icases Hdone with ⟨%mm, Hmt, HTM, #Hreg⟩
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  iexists ({ st with k := m.index, pending := true } : ApplyState)
  simp only [srvApi.srvChan]
  isplitl [Hst Hu]
  · iframe Hst Hu
  iintro Hc
  ihave Hfin : iprop(|={⊤}=> applyThreadQ γ q ⟨m.index, m.index, m.index, false⟩ ∗ token γ.pend ∗ unbumpWit γw)
    $$ [Hc Hcu]
  · icases Hc with (⟨⟨Hst, -, Hu⟩, %Hok⟩ | ⟨%pend, ⟨Hst, Hw⟩, %Hok⟩)
    · iapply (closeId_srvQ q γ _ γr γw E A m rfl hk hlen' (hid Hok) hcl) $$ Hinv Hp Hlb Hu [Hst Hcu]
      iunfold applyThreadQ; iframe Hst Hcu
    icases Hw with (⟨%hpd, Hu⟩ | Hw)
    · subst hpd
      have Hok' : apply.closeOk c rq log lg T X log := by
        simpa only [mvcc.commitLog, ↓reduceIte] using Hok
      iapply (closeId_srvQ q γ _ γr γw E A m rfl hk hlen' (hid Hok') hcl) $$ Hinv Hp Hlb Hu [Hst Hcu]
      iunfold applyThreadQ; iframe Hst Hcu
    ihave #Ht : iprop(□ (True : IProp GF)) $$ []
    · imodintro; itrivial
    ihave Hfin2 : iprop(|={⊤}=> applyThreadQ γ q ⟨m.index, m.index, m.index, false⟩ ∗ token γ.pend ∗
        (unbumpWit γw ∗ (srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m])))) $$ [Hw Hst Hcu]
    · iapply (writes_doneRQ (Rw := TRow.triv) γ q _ rfl (srvLink γr.raft.raft γw)
        iprop(bumpWit γw ∗ (srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m])))
        iprop(unbumpWit γw ∗ (srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m])))
        (lkStep_srvLink_doneBumped γ γr.raft.raft γw _ hk rfl _
          (lpAdv_id γw γ.ph γr E A m _ hlen'.symm hcl))) $$ Hinv Ht [Hw] [Hst Hcu]
      · iframe Hw Hp Hlb
      iunfold applyThreadQ; iframe Hst Hcu
    imod Hfin2 with ⟨Hst, Htok, Hu, -⟩
    imodintro; iframe Hst Htok Hu
  imod Hfin with ⟨Hst, Htok, Hu⟩
  imodintro
  iframe Happ Hrtm Hbe Hl Hu Hst
  iunfold batchLockInv; iexists mm; iframe; iexact Hreg

/-- `srvNxT_entry_at` at `applyThreadOpt γ qo` (`srvNxT_entry_atQ` at `qo.getD (1/2)`). -/
theorem srvNxT_entry_atOpt (qo : Option Qp) (γ : ApplyNames) (st : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1) (hi : m.index = st.p + 1)
    (hlt : uint.Z st.p < uint.Z m.index) (Lk : TLink GF)
    (hread : ∀ nm : SrvLate, latePub γw nm ∗ lendHalf γw false ∗ consLk γ Lk st ⊢
      lendHalf γw false ∗ consLk γ Lk st ∗ monoNatLbOwn nm.γp (uint.nat st.p)) :
    inv applyN (consInv (GF := GF) γ TRow.triv Lk) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ lendHalf γw false -∗ applyThreadOpt γ qo st ={⊤}=∗
      lendHalf γw false ∗ applyThreadOpt γ qo st ∗ srvNxT γr.raft.raft γw (kvModel γr.kv (A ++ [m])) := by
  simp only [applyThreadOpt_eq_Q]
  exact srvNxT_entry_atQ (qo.getD (1 : Qp).half) γ st γr γw E A m hlen hi hlt Lk hread

/-- `srvNxT_entry` at `applyThreadOpt γ qo` (`srvNxT_entryQ` at `qo.getD (1/2)`). -/
theorem srvNxT_entryOpt (qo : Option Qp) (γ : ApplyNames) (st : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1) (hi : m.index = st.p + 1)
    (hlt : uint.Z st.p < uint.Z m.index) :
    inv applyN (consInv (GF := GF) γ TRow.triv (srvLink γr.raft.raft γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ lendHalf γw false -∗ applyThreadOpt γ qo st ={⊤}=∗
      lendHalf γw false ∗ applyThreadOpt γ qo st ∗ srvNxT γr.raft.raft γw (kvModel γr.kv (A ++ [m])) := by
  simp only [applyThreadOpt_eq_Q]
  exact srvNxT_entryQ (qo.getD (1 : Qp).half) γ st γr γw E A m hlen hi hlt

/-- `hookClose_srv` at `applyThreadOpt γ qo` (`hookClose_srvQ` at `qo.getD (1/2)`). -/
theorem hookClose_srvOpt (qo : Option Qp) (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    {c : apply.Chain} {rq : apply.IRRModel} {log : mvcc.Log} {lg : Bool} {T : List w64} {X : apply.Outcome → Prop}
    (hid : apply.closeOk c rq log lg T X log → kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (srvLink γr.raft.raft γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗
      (hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendHalf γw false ∗
        unbumpWit γw) -∗
      ∃ x : (srvApi.srvChan γ γw).X, (srvApi.srvChan (GF := GF) γ γw).I x ∗
        ((((srvApi.srvChan γ γw).I x ∗ ⌜apply.closeOk c rq log lg T X log⌝) ∨ ∃ pend,
          (srvApi.srvChan γ γw).O pend x ∗ ⌜apply.closeOk c rq log lg T X (mvcc.commitLog log pend)⌝) ={⊤}=∗
        batchLockInv γ TM ∗ (applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗
          ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendHalf γw false ∗ unbumpWit γw)) := by
  simp only [applyThreadOpt_eq_Q]
  exact hookClose_srvQ (qo.getD (1 : Qp).half) γ TM γr γw E A m st ci b rt hlen hpre hid hcl

end proof

end EtcdGrove
end Perennial
