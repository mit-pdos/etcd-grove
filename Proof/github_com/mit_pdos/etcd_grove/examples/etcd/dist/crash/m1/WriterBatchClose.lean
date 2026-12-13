/- I-L. Entry close steps at the installed writer link. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkClose
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterSnapshot

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-L. An empty normal entry leaves the image unchanged. -/
theorem ilModel_nodata (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel)
    (ht : m.typ = W32 0) (hd : m.data = []) :
    ilModel γr k0 (A ++ [m]) = ilModel γr k0 A := by
  simp only [ilModel, srvImgModelOn, ← List.append_assoc, kvLeases_snoc_nonwrite _ _ m (Or.inl hd),
    restModelAt_append, restEntry_nodata _ m _ ht hd, kvRaftOfOn_snoc]
  rw [kvEntryOn, ite_eq_right (fun h => h.2 hd)]

/-- I-L. An invalid membership change leaves even the membership buckets unchanged. -/
theorem ilModel_rejected (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel)
    (cm : ConfChangeM) (ht : m.typ ≠ W32 0) (hd : ccDecodeV1 m.data = some cm)
    (hc : membership.ccValidOn
      (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk cm = false) :
    ilModel γr k0 (A ++ [m]) = ilModel γr k0 A := by
  simp only [ilModel, srvImgModelOn, ← List.append_assoc, kvLeases_snoc_nonwrite _ _ m (Or.inr (Or.inl ht)),
    restModelAt_append, restEntry_cc _ m cm _ ht hd, kvRaftOfOn_snoc]
  rw [kvEntryOn, ite_eq_right (fun h => ht h.1), ccRest, ite_eq_right (fun h => absurd h.2 (by rw [hc]; decide))]

/-- I-L. The final index store moves only the cached index. -/
theorem lkStep_writer_advance (γ : ApplyNames) (γr : ReadNames) (γw : GName) (k0 : Nat) (γil : GName)
    (s : ApplyState) (i : w64) :
    lkStep γ (writerLink (srvLink (GF := GF) γr.raft.raft γw) γr k0 γil) iprop(True) s { s with k := i } := by
  unfold lkStep
  iintro H
  icases lkMoveK_writer γ γr.raft.raft γw γr k0 γil s i $$ H with ⟨-, HL⟩
  imodintro; iexact HL

/-- I-L. Close a skipped entry. Both models are unchanged and the committed prefix reaches its new index. -/
theorem skip_done_writer (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ applyThread γ s ={⊤}=∗ applyThread γ { s with p := i } := by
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
    imod il_skip γr k0 γ.ph.ls s { s with p := i } i hp hi' rfl rfl hp $$ [$Hid $Hreach $Hil] with Hil
    imodintro
    iapply writerLink_close_opened γ γr γw k0 γil _ nm $$ [$Hp $HL $Hil]
  iintro #Hinv #Hp #Hlb Hst
  ihave Hw : iprop(□ (True : IProp GF) -∗ □ (True : IProp GF)) $$ []
  · iintro #H; iexact H
  iapply (skip_doneR (Rw := TRow.triv) γ s i hp hi hlt _ _ hstep) $$ Hinv Hw [Hp Hlb] Hst
  iframe Hp Hlb

/-- I-L. Close an entry with an unchanged KV log after a physical write.
The lower bound comes from the image update under the batch lock. -/
theorem closeId_writer (γ : ApplyNames) (s : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = true) (hk : uint.Z s.k = uint.Z s.p + 1)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z s.k)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ monoNatLbOwn γ.ph.ls (A ++ [m]).length -∗ unbumpWit γw -∗ applyThread γ s ={⊤}=∗
      applyThread γ { k := s.k, p := s.k, eff := s.k, pending := false } ∗ token γ.pend ∗ unbumpWit γw := by
  have hstep : (iprop(unbumpWit γw ∗ srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]) ∗ monoNatLbOwn γ.ph.ls (A ++ [m]).length)) ∗
      consLk γ (writerLink (srvLink γr.raft.raft γw) γr k0 γil) s ⊢ |==> (unbumpWit γw ∗
        consLk γ (writerLink (srvLink γr.raft.raft γw) γr k0 γil) ⟨s.k,s.k,s.k,false⟩) := by
    iintro ⟨⟨Hu, #HP, #HB, #Hlb⟩, HL⟩
    ihave #Hp := HP
    iunfold srvLatePub at Hp
    icases Hp with ⟨%nm, #Hp, -⟩
    icases writerLink_opened γ γr γw k0 γil s nm $$ [$Hp $HL] with ⟨HL, Hil⟩
    imod lkStep_srvLink_closeId γ γr.raft.raft γw _ s hk
      (fun nm => closeIdR_of_pub γw γr E A m s.k hlen hid nm) $$ [Hu HL] with ⟨Hu, HL⟩
    · iframe Hu HP HB HL
    have hc : uint.Z γr.raft.ai0 + (A ++ [m]).length = uint.Z s.k := by simp; omega
    ihave #Hreach : ilReach γr (uint.Z s.k) $$ []
    · iunfold ilReach
      iexists (A ++ [m])
      iframe HB
      ipureintro; exact hc.symm
    imod il_done γr k0 γ.ph.ls s ⟨s.k,s.k,s.k,false⟩ _ hk hc rfl rfl $$ [$Hlb $Hreach $Hil] with Hil
    imodintro
    iframe Hu
    iapply writerLink_close_opened γ γr γw k0 γil _ nm $$ [$Hp $HL $Hil]
  iintro #Hinv #Hp #Hlb #Hn Hu Hst
  ihave #Ht : iprop(□ (True : IProp GF)) $$ []
  · imodintro; itrivial
  iapply (writes_doneR (Rw := TRow.triv) γ s hp _ _ _ hstep) $$ Hinv Ht [Hu] Hst
  iframe Hu Hp Hlb Hn

end Perennial.EtcdGrove.etcd_dist.Skel
