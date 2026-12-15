/- I-L. Defs tier. **The installed writer's entry closes at any fraction `q` of `γ.cur`** (codex-1 #92 7689301274,
the agreement-only ordinary batch): `skip_done_writerQ`, `closeId_writerQ`, `closeRestSameQ` (`WriterBatchClose`) and
`srvPr_doneBumpedQ` (`SrvLentWrite`), the same proofs over `skip_doneRQ`/`writes_doneRQ` (`ApplyThreadQ`). -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterBatchClose
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentWrite
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyThreadQ

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 520000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `skip_done_writer` at any fraction `q`. -/
theorem skip_done_writerQ (q : Qp) (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hmeta : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A ∧ kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A)
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ applyThreadQ γ q s ={⊤}=∗ applyThreadQ γ q { s with p := i } := by
  have hi' : uint.Z i = uint.Z s.p + 1 := by subst hi; word
  have hstep : lkStep γ (writerLink (srvLink γr.raft.raft γw) γr k0 γil)
      iprop(srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m])) s { s with p := i } := by
    iintro ⟨⟨#HP, #HB⟩, HL⟩
    ihave #Hp := HP
    iunfold srvLatePub at Hp
    icases Hp with ⟨%nm, #Hp, -⟩
    icases writerLink_opened γ γr γw k0 γil s nm $$ [$Hp $HL] with ⟨HL, Hil⟩
    have hS := lkStep_srvLink_skipId γ γr.raft.raft γw
      iprop(srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m])) s i hp hi'
      (fun nm => idRow_of_pub γw γr E A m i hlen hid nm)
      (by
        iintro ⟨⟨Hp, -⟩, HB⟩
        iunfold srvLatePub at Hp
        icases Hp with ⟨%nm, Hp, -⟩
        iapply srvLink_B_pub γr.raft.raft γw nm $$ [$Hp $HB])
      (lpAdv_id γw γ.ph γr E A m (uint.Z i) hlen.symm hmeta.2)
    unfold lkStep at hS
    imod hS $$ [HL] with HL
    · iframe HP HB HL
    ihave #Hid : ilIdRow γr k0 (uint.Z i) $$ []
    · iunfold ilIdRow
      iintro !> %A' #HA %ha
      have hl : A'.length = (A ++ [m]).length := by simp; omega
      ihave %he := srvRLogLb_eq_of_len γr A' (A ++ [m]) hl $$ [$HA $HB]
      ipureintro; rw [he, List.dropLast_concat]; exact hiI
    ihave #Hreach : ilReach γr (uint.Z i) $$ []
    · iunfold ilReach
      iexists (A ++ [m])
      iframe HB
      ipureintro; simp; omega
    iunfold restLinkAt at Hil
    icases Hil with ⟨%e, %he, #Hmeta, Hil⟩
    ihave #Hnext := batchMetaRows_skip γr s.eff s.p i A m hi' hlen hmeta $$ [$Hmeta $HB]
    imod il_skip γr k0 γ.ph.ls {s with eff := e} {s with eff := e, p := i} i hp hi' rfl rfl hp
      $$ [$Hid $Hreach $Hil] with Hil
    ihave Hil : restLinkAt γr k0 γ.ph.ls {s with p := i} $$ [Hil]
    · iunfold restLinkAt
      iexists e
      iframe Hil Hnext
      ipureintro; exact he
    imodintro
    iapply writerLink_close_opened γ γr γw k0 γil _ nm $$ [$Hp $HL $Hil]
  iintro #Hinv #Hp #Hlb Hst
  ihave Hw : iprop(□ (True : IProp GF) -∗ □ (True : IProp GF)) $$ []
  · iintro #H; iexact H
  iapply (skip_doneRQ (Rw := TRow.triv) γ q s i hp hi hlt _ _ hstep) $$ Hinv Hw [Hp Hlb] Hst
  iframe Hp Hlb

/-- `closeId_writer` at any fraction `q`. -/
theorem closeId_writerQ (q : Qp) (γ : ApplyNames) (s : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = true) (hk : uint.Z s.k = uint.Z s.p + 1)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z s.k)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ monoNatLbOwn γ.ph.ls (A ++ [m]).length -∗ unbumpWit γw -∗ applyThreadQ γ q s ={⊤}=∗
      applyThreadQ γ q { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗ unbumpWit γw := by
  have hstep : (iprop(unbumpWit γw ∗ srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]) ∗ monoNatLbOwn γ.ph.ls (A ++ [m]).length)) ∗
      consLk γ (writerLink (srvLink γr.raft.raft γw) γr k0 γil) s ⊢ |==> (unbumpWit γw ∗
        consLk γ (writerLink (srvLink γr.raft.raft γw) γr k0 γil) ⟨s.k,s.k,s.k,false⟩) := by
    iintro ⟨⟨Hu, #HP, #HB, #Hlb⟩, HL⟩
    ihave #Hp := HP
    iunfold srvLatePub at Hp
    icases Hp with ⟨%nm, #Hp, -⟩
    icases writerLink_opened γ γr γw k0 γil s nm $$ [$Hp $HL] with ⟨HL, Hil⟩
    imod lkStep_srvLink_closeId γ γr.raft.raft γw _ s hk
      (fun nm => closeIdR_of_pub γw γr E A m s.k hlen hid nm)
      (lpAdv_id γw γ.ph γr E A m (uint.Z s.k) hlen.symm hcl) $$ [Hu HL] with ⟨Hu, HL⟩
    · iframe Hu HP HB HL
    have hc : uint.Z γr.raft.ai0 + (A ++ [m]).length = uint.Z s.k := by simp; omega
    ihave #Hreach : ilReach γr (uint.Z s.k) $$ []
    · iunfold ilReach
      iexists (A ++ [m])
      iframe HB
      ipureintro; exact hc.symm
    imod restLink_done γr k0 γ.ph.ls s _ hk hc $$ [$Hlb $Hreach $Hil] with Hil
    imodintro
    iframe Hu
    iapply writerLink_close_opened γ γr γw k0 γil _ nm $$ [$Hp $HL $Hil]
  iintro #Hinv #Hp #Hlb #Hn Hu Hst
  ihave #Ht : iprop(□ (True : IProp GF)) $$ []
  · imodintro; itrivial
  iapply (writes_doneRQ (Rw := TRow.triv) γ q s hp _ _ _ hstep) $$ Hinv Ht [Hu] Hst
  iframe Hu Hp Hlb Hn

/-- `closeRestSame` at any fraction `q`. -/
theorem closeRestSameQ (q : Qp) (γ : ApplyNames) (s : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = true) (hk : uint.Z s.k = uint.Z s.p + 1)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z s.k)
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗
      ((unbumpWit γw ∗ ⌜kvModel γr.kv (A ++ [m]) = kvModel γr.kv A⌝) ∨ bumpWit γw) -∗
      applyThreadQ γ q s ={⊤}=∗
      applyThreadQ γ q { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗ unbumpWit γw := by
  have hstep : (iprop(((unbumpWit γw ∗ ⌜kvModel γr.kv (A ++ [m]) = kvModel γr.kv A⌝) ∨ bumpWit γw) ∗
      srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]))) ∗
      consLk γ (writerLink (srvLink γr.raft.raft γw) γr k0 γil) s ⊢ |==> (unbumpWit γw ∗
        consLk γ (writerLink (srvLink γr.raft.raft γw) γr k0 γil) ⟨s.k,s.k,s.k,false⟩) := by
    iintro ⟨⟨Hu, #HP, #HB⟩, HL⟩
    ihave #Hp := HP
    iunfold srvLatePub at Hp
    icases Hp with ⟨%nm, #Hp, -⟩
    icases writerLink_opened γ γr γw k0 γil s nm $$ [$Hp $HL] with ⟨HL, Hil⟩
    ihave Hstep : iprop(|==> (unbumpWit γw ∗ consLk γ (srvLink γr.raft.raft γw) ⟨s.k,s.k,s.k,false⟩))
        $$ [Hu HL]
    · icases Hu with (⟨Hu, %hid⟩ | Hw)
      · iapply lkStep_srvLink_closeId γ γr.raft.raft γw _ s hk
          (fun nm => closeIdR_of_pub γw γr E A m s.k hlen hid nm)
          (lpAdv_id γw γ.ph γr E A m (uint.Z s.k) hlen.symm hcl)
        iframe Hu HP HB HL
      imod (lkStep_srvLink_doneBumped γ γr.raft.raft γw s hk hp _
          (lpAdv_id γw γ.ph γr E A m (uint.Z s.k) hlen.symm hcl)) $$ [Hw HL] with ⟨⟨Hu, -⟩, HL⟩
      · iframe Hw HP HB HL
      imodintro; iframe Hu HL
    imod Hstep with ⟨Hu, HL⟩
    have hc : uint.Z γr.raft.ai0 + (A ++ [m]).length = uint.Z s.k := by simp; omega
    ihave #Hreach : ilReach γr (uint.Z s.k) $$ []
    · iunfold ilReach
      iexists (A ++ [m])
      iframe HB
      ipureintro; exact hc.symm
    ihave #Hid : ilIdRow γr k0 (uint.Z s.k) $$ []
    · iunfold ilIdRow
      iintro !> %A' #HA %ha
      have hl : A'.length = (A ++ [m]).length := by simp; omega
      ihave %he := srvRLogLb_eq_of_len γr A' (A ++ [m]) hl $$ [$HA $HB]
      ipureintro; rw [he, List.dropLast_concat]; exact hiI
    imod restLink_kv γr k0 γ.ph.ls s hk $$ [$Hid $Hreach $Hil] with Hil
    imodintro
    iframe Hu
    iapply writerLink_close_opened γ γr γw k0 γil _ nm $$ [$Hp $HL $Hil]
  iintro #Hinv #Hp #Hlb Hu Hst
  ihave #Ht : iprop(□ (True : IProp GF)) $$ []
  · imodintro; itrivial
  iapply (writes_doneRQ (Rw := TRow.triv) γ q s hp _ _ _ hstep) $$ Hinv Ht [Hu] Hst
  iframe Hu Hp Hlb

/-- `srvPr_doneBumped` at any fraction `q`. -/
theorem srvPr_doneBumpedQ (q : Qp) (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (γb γw : GName)
    (s : ApplyState) (hp : s.pending = true) (c : Nat)
    (hk : uint.Z s.k = uint.Z s.p + 1) (hc : uint.Z γr.raft.ai0 + c = uint.Z s.k)
    -- (2026-12-14) the claim slot's move to `k`, from `Rc`
    (Rc : IProp GF) (hcR : lpAdv γr.raft.raft γw γ.ph (uint.Z s.k) Rc) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γb)) ∗
    applyThreadQ γ q s ∗ bumpWit γw ∗ dghostVar γb DFrac.discard true ∗ monoNatLbOwn γ.ph.ls c ∗ ilReach γr (uint.Z s.k) ∗ Rc ⊢
    |={⊤}=> applyThreadQ γ q ⟨s.k,s.k,s.k,false⟩ ∗ token γ.pend ∗ unbumpWit γw := by
  have hB : unbumpWit (GF := GF) γw ∗ (srvLink γr.raft.raft γw).B ⊢ iprop(False) := by
    unfold unbumpWit
    iintro ⟨⟨%nm, #Hp, -⟩, HB⟩
    iapply srvLink_B_pub γr.raft.raft γw nm $$ [$Hp $HB]
  iintro ⟨#Hinv, Hst, Hw, #Hb, #Hlb, #Hreach, HRc⟩
  ihave #Ht : iprop(□ (True : IProp GF)) $$ []
  · imodintro; itrivial
  imod (writes_doneRQ (Rw := TRow.triv) γ q s hp (writerLink (srvLink γr.raft.raft γw) γr k0 γb)
    (iprop((bumpWit γw ∗ Rc) ∗ dghostVar γb DFrac.discard true ∗ monoNatLbOwn γ.ph.ls c ∗ ilReach γr (uint.Z s.k)))
    iprop(unbumpWit γw ∗ Rc) (writerLink_done γ (srvLink γr.raft.raft γw) γr k0 γb s c hk hc _ _
       (lkStep_srvLink_doneBumped γ γr.raft.raft γw s hk hp Rc hcR)
       (by iintro ⟨⟨Hu, -⟩, HB⟩; iapply hB $$ [$Hu $HB]))) $$ Hinv Ht [Hw HRc] Hst with ⟨Hst, Htok, Hu, -⟩
  · iframe Hw HRc Hb Hlb Hreach
  imodintro; iframe Hst Htok Hu

/-- `skip_done_writer` at `applyThreadOpt γ qo` (`skip_done_writerQ` at `qo.getD (1/2)`). -/
theorem skip_done_writerOpt (qo : Option Qp) (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hmeta : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A ∧ kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A)
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ applyThreadOpt γ qo s ={⊤}=∗ applyThreadOpt γ qo { s with p := i } := by
  simp only [applyThreadOpt_eq_Q]
  exact skip_done_writerQ (qo.getD (1 : Qp).half) γ s i γr γw E k0 γil A m hp hi hlt hlen hid hmeta hiI

/-- `closeId_writer` at `applyThreadOpt γ qo` (`closeId_writerQ` at `qo.getD (1/2)`). -/
theorem closeId_writerOpt (qo : Option Qp) (γ : ApplyNames) (s : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = true) (hk : uint.Z s.k = uint.Z s.p + 1)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z s.k)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ monoNatLbOwn γ.ph.ls (A ++ [m]).length -∗ unbumpWit γw -∗ applyThreadOpt γ qo s ={⊤}=∗
      applyThreadOpt γ qo { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗ unbumpWit γw := by
  simp only [applyThreadOpt_eq_Q]
  exact closeId_writerQ (qo.getD (1 : Qp).half) γ s γr γw E k0 γil A m hp hk hlen hid hcl

/-- `closeRestSame` at `applyThreadOpt γ qo` (`closeRestSameQ` at `qo.getD (1/2)`). -/
theorem closeRestSameOpt (qo : Option Qp) (γ : ApplyNames) (s : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = true) (hk : uint.Z s.k = uint.Z s.p + 1)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z s.k)
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A)
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗
      ((unbumpWit γw ∗ ⌜kvModel γr.kv (A ++ [m]) = kvModel γr.kv A⌝) ∨ bumpWit γw) -∗
      applyThreadOpt γ qo s ={⊤}=∗
      applyThreadOpt γ qo { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗ unbumpWit γw := by
  simp only [applyThreadOpt_eq_Q]
  exact closeRestSameQ (qo.getD (1 : Qp).half) γ s γr γw E k0 γil A m hp hk hlen hiI hcl

/-- `srvPr_doneBumped` at `applyThreadOpt γ qo` (`srvPr_doneBumpedQ` at `qo.getD (1/2)`). -/
theorem srvPr_doneBumpedOpt (qo : Option Qp) (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (γb γw : GName)
    (s : ApplyState) (hp : s.pending = true) (c : Nat)
    (hk : uint.Z s.k = uint.Z s.p + 1) (hc : uint.Z γr.raft.ai0 + c = uint.Z s.k)
    (Rc : IProp GF) (hcR : lpAdv γr.raft.raft γw γ.ph (uint.Z s.k) Rc) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γb)) ∗
    applyThreadOpt γ qo s ∗ bumpWit γw ∗ dghostVar γb DFrac.discard true ∗ monoNatLbOwn γ.ph.ls c ∗ ilReach γr (uint.Z s.k) ∗ Rc ⊢
    |={⊤}=> applyThreadOpt γ qo ⟨s.k,s.k,s.k,false⟩ ∗ token γ.pend ∗ unbumpWit γw := by
  simp only [applyThreadOpt_eq_Q]
  exact srvPr_doneBumpedQ (qo.getD (1 : Qp).half) γ γr k0 γb γw s hp c hk hc Rc hcR

end Perennial.EtcdGrove.etcd_dist.Skel
