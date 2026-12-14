/- I-L. Publish both components of the writer's link at the committed
prefix. The counter half comes from the current backend's boot state. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentWrite
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkClose

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 620000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [go_etcd_io.raft.v3.Assumptions]

/-- I-L. At the opened prefix, publication transfers the existing half to
the live link. Both identity intervals have equal endpoints. -/
theorem restLink_of_opened (γr : ReadNames) (k0 : Nat) (π : ApplyPhys) (s : ApplyState)
    (A : List EntryModel) (h0 : γr.raft.ai0 = W64 0) (he : s.eff = s.p)
    (hp : s.p = π.m0.1) (hA : uint.Z s.p = uint.Z γr.raft.ai0 + A.length) :
    lsOwn (GF := GF) π ∗ srvRLogLb γr.raft A ⊢ restLinkAt γr k0 π.ls s := by
  iintro ⟨Hls, #HA⟩
  iunfold lsOwn at Hls
  iunfold restLinkAt
  iexists s.eff
  isplitr
  · ipureintro; exact Int.le_refl _
  isplitr; · rw [he]; iapply batchMetaRows_at
  iunfold ilLk
  iexists (uint.nat π.m0.1)
  iframe Hls
  isplitr
  · ipureintro
    have hn : (uint.nat π.m0.1 : Int) = uint.Z π.m0.1 := by simp [uint.nat]
    unfold ilBound
    rw [he, hp, h0, hn]
    have hx : uint.Z (W64 0) = 0 := by simp
    rw [h0, hp, hx] at hA
    split <;> omega
  isplitr
  · rw [he]; iapply ilRows_at
  iunfold ilReach
  iexists A
  iframe HA
  ipureintro; exact hA

/-- I-L. At restart the protocol can raise the effective index to the
opened prefix before publishing. Its boot state retains the counter half. -/
theorem writerLink_effRaise (γA : ApplyNames) (γ : SrvRaft) (γw : GName)
    (γr : ReadNames) (k0 : Nat) (γil : GName) (s : ApplyState) (e : w64)
    (hp : s.pending = false) (he : uint.Z e ≤ uint.Z (ciEff γA s.k)) :
    inv applyN (consInv (GF := GF) γA TRow.triv (writerLink (srvLink γ γw) γr k0 γil)) ∗
      dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗ applyThread γA s ⊢
      |={⊤}=> dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗ applyThread γA { s with eff := e } := by
  refine srvLink_effRaise_at γA γw (writerLink (srvLink γ γw) γr k0 γil) ?_ s e hp he
  intro π t
  simp only [writerLink]
  iintro ⟨Hw, HI, -⟩
  iapply srvLink_unpublished γ γw π t $$ [$Hw $HI]

/-- I-L. Once the boot has ended and the thread has reached the opened
prefix, publish the server slot, install the writer and return the thread.
The late slot's remaining half rules out an earlier publication. -/
theorem writerLink_publish_at (γA : ApplyNames) (Rw : TRow GF) (γ : SrvRaft) (γw : GName)
    (γr : ReadNames) (k0 : Nat) (γi : GName) (nm0 : SrvLate)
    (s : ApplyState) (A : List EntryModel) (pd : Option (List mvcc.Change))
    (hr : γr.raft = lateRN γ nm0) (h0 : γr.raft.ai0 = W64 0) (he : s.eff = s.p)
    (hA : uint.Z s.p = uint.Z nm0.ai0 + A.length) :
    inv applyN (consInv (GF := GF) γA Rw (writerLink (srvLink γ γw) γr k0 γi)) ∗
      dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗
      dghostVar γi (DFrac.own (1 : Qp).half) false ∗ applyThread γA s ∗ bootEnded γA ∗
      ghostVar nm0.γs.st (1 : Qp).half.half.half (kvModel nm0.γk A, pd) ∗ srvRLogLb γr.raft A ⊢
      |={⊤}=> ∃ nm : SrvLate, latePub γw nm ∗
        ⌜nm.γs = nm0.γs ∧ nm.γk = nm0.γk ∧ nm.pre = nm0.pre ∧ nm.ai0 = nm0.ai0⌝ ∗
        lendHalf γw false ∗ unbumpWit γw ∗ dghostVar γi DFrac.discard true ∗ applyThread γA s := by
  iintro ⟨#Hinv, Hw, HiK, Hst, #He, Hm, #Hlb⟩
  imod (mono_nat_own_alloc (GF := GF) (uint.nat s.p)) with ⟨%γp, Hc, -⟩
  imod (token_alloc (GF := GF)) with ⟨%γb, Hb⟩
  imod (token_alloc (GF := GF)) with ⟨%γu, Hu⟩
  imod (ghostVar_alloc (GF := GF) false) with ⟨%γl, Hl⟩
  ihave ⟨Hl1, Hl2⟩ := (ghostVar_split_half γl (1 : Qp) false).1 $$ Hl
  let nm : SrvLate := ⟨nm0.γs, nm0.γk, nm0.pre, nm0.ai0, γp, γb, γl, γu⟩
  ihave Hix : ixLinkAt (GF := GF) γ nm s $$ [Hm Hc Hb]
  · iunfold ixLinkAt
    iexists pd, A
    iframe Hm Hc
    isplitr
    · rw [show (⟨γ, nm.pre, nm.ai0⟩ : ServerRaftNames) = γr.raft from hr.symm]
      iexact Hlb
    isplitr
    · ipureintro; left; rw [he, hA]; exact ⟨Int.le_refl _, Int.le_refl _⟩
    isplitr
    · iunfold idRows; rw [he]; iintro !> %j %hj
      exact False.elim (by omega)
    iright; iframe Hb
    ipureintro; rw [hA]; exact Int.le_refl _
  imod inv_acc (show (↑applyN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with Hi
  iunfold applyThread at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_open (Lk := writerLink (srvLink γ γw) γr k0 γi) γA $$ [$Hi $Hcu] with
    ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hrst, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hrest⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  iunfold consLk at HL
  isimp only [writerLink, srvLink_B, ilTLink, srvLink_IL] at HL
  icases HL with (⟨⟨HB, HiB⟩, Hls, %hp⟩ | ⟨-, ⟨%nm', Hp, -⟩, -⟩)
  rotate_left
  · iexfalso
    iunfold latePub at Hp
    icombine Hw Hp gives %Hc
    obtain ⟨-, h⟩ := Hc
    exact absurd h (by simp)
  ihave Hil := restLink_of_opened γr k0 γA.ph s A h0 he hp (by rw [hr]; exact hA) $$ [$Hls $Hlb]
  imod dghostVar_update_halves (some nm) γw none none $$ Hw HB with ⟨Hw, -⟩
  imod dghostVar_persist γw _ _ $$ Hw with #Hw
  ihave #Hp : latePub (GF := GF) γw nm $$ []
  · iunfold latePub; iexact Hw
  imod dghostVar_update_halves true γi false false $$ HiK HiB with ⟨HiK, -⟩
  imod dghostVar_persist γi _ _ $$ HiK with #Hinst
  imod Hclose $$ [Hci Hrst Hix Hl1 Hil Hk Hs Hrest] with -
  · inext
    iapply consInv_close (Lk := writerLink (srvLink γ γw) γr k0 γi) γA l s s mi w
      (Int.le_refl _) s.eff s.p ⟨rfl, rfl⟩
    iframe Hci Hrst Hir
    isplitl [Hix Hl1 Hil]
    · iunfold consLk
      iright
      isimp only [writerLink, srvLink_IL]
      iframe He Hil
      iexists nm
      iframe Hp
      ileft
      iframe Hix Hl1
    ileft
    iunfold consInvAt
    iframe Hk Hs Hrest
  imodintro
  iexists nm
  iframe Hp Hinst
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  isplitl [Hl2]
  · iunfold lendHalf; iexists nm; iframe Hp Hl2
  isplitl [Hu]
  · iunfold unbumpWit; iexists nm; iframe Hp Hu
  iunfold applyThread; iframe Hst Hcu

/-- I-L. Pre-publication `eff` raise at `writerLink` and any fraction `q` of `γA.cur`. -/
theorem writerLink_effRaiseQ (γA : ApplyNames) (q : Qp) (γ : SrvRaft) (γw : GName)
    (γr : ReadNames) (k0 : Nat) (γi : GName) (s : ApplyState) (e : w64)
    (hp : s.pending = false) (he : uint.Z e ≤ uint.Z (ciEff γA s.k)) :
    inv applyN (consInv (GF := GF) γA TRow.triv (writerLink (srvLink γ γw) γr k0 γi)) ∗
      dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗ applyThreadQ γA q s ⊢
      |={⊤}=> dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗
        applyThreadQ γA q { s with eff := e } := by
  exact srvLink_effRaise_atQ γA q γw (writerLink (srvLink γ γw) γr k0 γi)
    (fun π t => by
      iintro ⟨Hw, HI⟩
      isimp only [writerLink] at HI
      icases HI with ⟨Hsrv, -⟩
      iapply srvLink_unpublished γ γw π t $$ [$Hw $Hsrv])
    s e hp he

/-- I-L. `writerLink_publish_at` at any fraction `q` of `γA.cur` (agreement only, never mutates `γA.cur`). -/
theorem writerLink_publish_atQ (γA : ApplyNames) (q : Qp) (Rw : TRow GF) (γ : SrvRaft) (γw : GName)
    (γr : ReadNames) (k0 : Nat) (γi : GName) (nm0 : SrvLate)
    (s : ApplyState) (A : List EntryModel) (pd : Option (List mvcc.Change))
    (hr : γr.raft = lateRN γ nm0) (h0 : γr.raft.ai0 = W64 0) (he : s.eff = s.p)
    (hA : uint.Z s.p = uint.Z nm0.ai0 + A.length) :
    inv applyN (consInv (GF := GF) γA Rw (writerLink (srvLink γ γw) γr k0 γi)) ∗
      dghostVar γw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗
      dghostVar γi (DFrac.own (1 : Qp).half) false ∗ applyThreadQ γA q s ∗ bootEnded γA ∗
      ghostVar nm0.γs.st (1 : Qp).half.half.half (kvModel nm0.γk A, pd) ∗ srvRLogLb γr.raft A ⊢
      |={⊤}=> ∃ nm : SrvLate, latePub γw nm ∗
        ⌜nm.γs = nm0.γs ∧ nm.γk = nm0.γk ∧ nm.pre = nm0.pre ∧ nm.ai0 = nm0.ai0⌝ ∗
        lendHalf γw false ∗ unbumpWit γw ∗ dghostVar γi DFrac.discard true ∗ applyThreadQ γA q s := by
  iintro ⟨#Hinv, Hw, HiK, Hst, #He, Hm, #Hlb⟩
  imod (mono_nat_own_alloc (GF := GF) (uint.nat s.p)) with ⟨%γp, Hc, -⟩
  imod (token_alloc (GF := GF)) with ⟨%γb, Hb⟩
  imod (token_alloc (GF := GF)) with ⟨%γu, Hu⟩
  imod (ghostVar_alloc (GF := GF) false) with ⟨%γl, Hl⟩
  ihave ⟨Hl1, Hl2⟩ := (ghostVar_split_half γl (1 : Qp) false).1 $$ Hl
  let nm : SrvLate := ⟨nm0.γs, nm0.γk, nm0.pre, nm0.ai0, γp, γb, γl, γu⟩
  ihave Hix : ixLinkAt (GF := GF) γ nm s $$ [Hm Hc Hb]
  · iunfold ixLinkAt
    iexists pd, A
    iframe Hm Hc
    isplitr
    · rw [show (⟨γ, nm.pre, nm.ai0⟩ : ServerRaftNames) = γr.raft from hr.symm]
      iexact Hlb
    isplitr
    · ipureintro; left; rw [he, hA]; exact ⟨Int.le_refl _, Int.le_refl _⟩
    isplitr
    · iunfold idRows; rw [he]; iintro !> %j %hj
      exact False.elim (by omega)
    iright; iframe Hb
    ipureintro; rw [hA]; exact Int.le_refl _
  imod inv_acc (show (↑applyN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with Hi
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst, Hcu⟩
  icases consInv_openQ (Lk := writerLink (srvLink γ γw) γr k0 γi) γA q $$ [$Hi $Hcu] with
    ⟨Hcu, Hci, %l, %s0, %mi, %w, Hi, Hrst, #Hir, HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk, Hs, Hrest⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_, rfl⟩ := Heq
  iunfold consLk at HL
  isimp only [writerLink, srvLink_B, ilTLink, srvLink_IL] at HL
  icases HL with (⟨⟨HB, HiB⟩, Hls, %hp⟩ | ⟨-, ⟨%nm', Hp, -⟩, -⟩)
  rotate_left
  · iexfalso
    iunfold latePub at Hp
    icombine Hw Hp gives %Hc
    obtain ⟨-, h⟩ := Hc
    exact absurd h (by simp)
  ihave Hil := restLink_of_opened γr k0 γA.ph s A h0 he hp (by rw [hr]; exact hA) $$ [$Hls $Hlb]
  imod dghostVar_update_halves (some nm) γw none none $$ Hw HB with ⟨Hw, -⟩
  imod dghostVar_persist γw _ _ $$ Hw with #Hw
  ihave #Hp : latePub (GF := GF) γw nm $$ []
  · iunfold latePub; iexact Hw
  imod dghostVar_update_halves true γi false false $$ HiK HiB with ⟨HiK, -⟩
  imod dghostVar_persist γi _ _ $$ HiK with #Hinst
  imod Hclose $$ [Hci Hrst Hix Hl1 Hil Hk Hs Hrest] with -
  · inext
    iapply consInv_close (Lk := writerLink (srvLink γ γw) γr k0 γi) γA l s s mi w
      (Int.le_refl _) s.eff s.p ⟨rfl, rfl⟩
    iframe Hci Hrst Hir
    isplitl [Hix Hl1 Hil]
    · iunfold consLk
      iright
      isimp only [writerLink, srvLink_IL]
      iframe He Hil
      iexists nm
      iframe Hp
      ileft
      iframe Hix Hl1
    ileft
    iunfold consInvAt
    iframe Hk Hs Hrest
  imodintro
  iexists nm
  iframe Hp Hinst
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  isplitl [Hl2]
  · iunfold lendHalf; iexists nm; iframe Hp Hl2
  isplitl [Hu]
  · iunfold unbumpWit; iexists nm; iframe Hp Hu
  iunfold applyThreadQ; iframe Hst Hcu

end Perennial.EtcdGrove.etcd_dist.Skel
