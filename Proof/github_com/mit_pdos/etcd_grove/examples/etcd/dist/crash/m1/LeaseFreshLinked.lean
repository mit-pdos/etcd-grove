/- The unopened data store bounds the previous spender at zero. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseRestartLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeasePrimaryForce

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Iris.Std Fs backend

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

theorem spenderRun_split (P : IProp GF) (γ : ServerRaftNames) (k : KVNames) (id : w64) (reg : GName)
    (lm : lease.Mode) (h : k.lm = lm) :
    (if lm = .revocable then iprop(P ∗ spenderRun γ k id reg) else P) ⊢ P ∗ spenderRun γ k id reg := by
  by_cases he : lm = .revocable
  · rw [ite_eq_left he]
  simp only [spenderRun, h, he, ↓reduceIte]
  iintro H; iframe H

theorem spenderRun_open {γ : SrvRaft} {k : KVNames} (ρ : ReqNames) (id : w64) (reg r : GName)
    (hc : kvCongr ρ.rd.kv k) (hr : ρ.rd.raft = ⟨{ γ with reg := r }, [], W64 0⟩) :
    spenderRun (GF := GF) ⟨γ, [], W64 0⟩ k id reg ⊢
      ⌜ρ.rd.kv.lm = .revocable⌝ -∗ ∃ a f, spLive ρ.rd.raft ρ.rd.kv id a reg f := by
  iintro H %hm
  rw [hr]
  have hk : k.lm = .revocable := hc.2.2.2.2.2.2.2.2.1.symm.trans hm
  simp only [spenderRun, hk, ↓reduceIte]
  icases H with ⟨%a, %f, Hl⟩
  iexists a, f
  rw [← spLive_rebind γ r id a reg f hc.symm]
  iexact Hl

end
section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

private theorem fresh_floor_zero (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) (w : Robust.WalAbs) (hw : noRecord w) (j : Nat) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
    dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
      walBootPin γf w ∗ monoNatLbOwn γf j ⊢ ⌜j = 0⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Hrep, Hv, #Hw, #Hlb⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, -, -, -, -, -, %n, -, -, %ph, Hv', -, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨-, HK, -, %w', #Hw', %hn⟩
  icases walBootPin_agree γf w w' $$ Hw Hw' with %ew
  have hn0 : n = 0 := by
    rcases hn.1 (ew ▸ hw) with h | ⟨-, hc, -⟩
    · exact h
    · cases hc
  ihave HK : iprop(∃ f : Nat, floorAuth (GF := GF) γf f ∗ ⌜n = 0 → f = 0⌝) $$ [HK]
  · rcases hdb : d.db with _ | D
    · isimp only [hdb, orow_none] at HK
      iexact HK
    · isimp only [hdb, orow_some] at HK
      iunfold dsKBFZ at HK
      icases HK with ⟨-, Hf⟩
      iunfold bornFloorZ at Hf
      icases Hf with ⟨%f, Hf, %hf⟩
      iexists f; iframe Hf; ipureintro; exact hf.2.2
  icases HK with ⟨%f, Hf, %hf⟩
  ihave %hj := floorAuth_lb_valid γf f j $$ Hf Hlb
  ipureintro; exact Nat.eq_zero_of_le_zero (by rw [hf hn0] at hj; exact hj)

theorem fresh_spender (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd : GName)
    (WLb : GName → Nat → IProp GF) [∀ f j, Timeless (WLb f j)] (γ : ServerRaftNames) (k : KVNames) (id : w64) (a : GName) (f : Nat) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
    isDataStoreUB c img eqD L γd WLb ∗ dataInvB c img eqD L γd WLb ∗ spLive γ k id a c.γr f ⊢ |NC={⊤}=>
      isDataStoreUB c img eqD L γd WLb ∗ spLive γ k id a c.γr 0 := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Hs, #Hd, Hl⟩ Hnc
  imod spLive_receipt γ k id a c.γr f $$ Hl Hnc with ⟨Hnc, Hl, (%hz | ⟨%P, %old, -, #Hm, #Hlb, %hf⟩)⟩
  · subst f; imodintro; iframe Hnc Hs Hl
  by_cases hz : P.length = 0
  · have : P = [] := List.eq_nil_of_length_eq_zero hz
    subst P; subst f; imodintro; iframe Hnc Hs
    iExactEq Hl; rfl
  iunfold isDataStoreUB at Hs
  icases Hs with ⟨%γf, %g, #Hpin, -, #Hstore, Hv, -⟩
  iunfold dataInvB at Hd
  icases Hd with ⟨%γf', %g', %w, #Hpin', %hw, -, #Hw⟩
  ihave %he := bornPinD_agree γd γf γf' $$ Hpin Hpin'
  subst γf'
  iunfold dataStoreB at Hstore
  icases Hstore with ⟨#Hinv, -, -, #Hreg⟩
  ihave Hconv := floorInvB_lb _ _ _ _ old P.length (Nat.pos_of_ne_zero hz) $$ [$Hreg $Hm $Hlb]
  imod Hconv $$ Hnc with ⟨Hnc, #Hcur⟩
  ihave Hacc := inv_nc_acc (P := dataRepB c eqD L g γd γf (WLb γf))
    (Q := token g.γt) (E := ⊤) (N := dataBN) (by simp) $$ Hinv
  imod Hacc $$ Hnc with ⟨Hnc, >Hi, Hclose⟩
  ihave %hj := fresh_floor_zero c eqD L g γd γf (WLb γf) w hw.2.1 P.length $$ [$Hi $Hv $Hw $Hcur]
  exact absurd hj hz

end
open go_etcd_io.etcd.server.v3.etcdserver.cindex etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
open WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

open Iris.Std Fs backend storage

theorem memberRestart_spender_at [HasExt reflectExt] (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (γ : ServerRaftNames) (k : KVNames) (id : w64)
    (γA : ApplyNames) (ρw : GName) (s : Loc) (c0 : Nat)
    (γB : BNames) (I J : Ino) (idx : w64) (A : List EntryModel) (hA : uint.nat idx = A.length) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    (memberRestartSeam c d bl i π a L γw γd γf γA ρw).TkS s c0 γB I J idx ∗
      srvRLogLb γ A ∗ (⌜k.lm = .revocable⌝ -∗ ∃ b f, spLive γ k id b (memberDataNU c d bl i).γr f) ⊢ |NC={⊤}=>
        (memberRestartSeam c d bl i π a L γw γd γf γA ρw).TkS s c0 γB I J idx ∗
        (⌜k.lm = .revocable⌝ -∗ ∃ b f, spLive γ k id b (memberDataNU c d bl i).γr f ∗ ⌜f ≤ uint.nat (kvClaim k A)⌝) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨Ht, #Hlb, Hsp⟩ Hnc
  by_cases hm : k.lm = .revocable
  · ihave ⟨%b, %f, Hl⟩ := Hsp $$ %hm
    imod memberRestart_spender c d bl i π a L γw γd γf γA ρw s c0 γB I J idx γ k id b f A hA
      $$ [$Ht $Hlb $Hl] Hnc with ⟨Hnc, Ht, Hl⟩
    imodintro; iframe Hnc Ht; iintro _; iexists b, f; iexact Hl
  imodintro; iframe Hnc Ht; iintro %h; exact absurd h hm

theorem fresh_spender_at (a : Inputs) (L : GooseLocalGS etcdDistGF) (γd : GName)
    (γ : ServerRaftNames) (k : KVNames) (id : w64) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ((member c d bl i (pinInputs a)).FD L).isDataStoreU γd ∗
      (⌜k.lm = .revocable⌝ -∗ ∃ b f, spLive γ k id b (memberDataNU c d bl i).γr f) ⊢ |NC={⊤}=>
    ((member c d bl i (pinInputs a)).FD L).isDataStoreU γd ∗
      (⌜k.lm = .revocable⌝ -∗ ∃ b, spLive γ k id b (memberDataNU c d bl i).γr 0) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  simp only [member, ImgR.ofParts, parts, FDB]
  iintro ⟨Hds, Hsp⟩ Hnc
  by_cases hm : k.lm = .revocable
  · icases Hds with ⟨Hs, #Hd⟩
    ihave ⟨%b, %f, Hl⟩ := Hsp $$ %hm
    imod fresh_spender (memberDataNU c d bl i) _ _ L γd _ γ k id b f
      $$ [$Hs $Hd $Hl] Hnc with ⟨Hnc, Hs, Hl⟩
    imodintro; iframe Hnc Hs Hd; iintro _; iexists b; iexact Hl
  imodintro; iframe Hnc Hds; iintro %h; exact absurd h hm

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
