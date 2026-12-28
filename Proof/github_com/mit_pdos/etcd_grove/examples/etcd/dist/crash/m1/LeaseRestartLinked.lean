/- Recover the spender's claim bound using the selected restart ticket.
A torn snapshot can change the image between boots. The registered
database bound survives that change and is below the running ceiling. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseSpender
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornRmSup
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartTicketsLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.etcdserver.cindex etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

open Iris.Std Fs backend

section bound
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- A new memory-storage registration leaves the spent prefix unchanged. -/
theorem spLive_rebind (γ : SrvRaft) (r : GName) {k k' : KVNames} (id : w64) (a reg : GName) (f : Nat)
    (h : kvCongr k k') :
    spLive (GF := GF) ⟨γ, [], W64 0⟩ k id a reg f =
      spLive ⟨{ γ with reg := r }, [], W64 0⟩ k' id a reg f := by
  obtain ⟨-, hc, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht, -⟩ := h
  unfold spLive spBody spSaved spRow kvClaim; rw [hc, ht]; rfl

theorem floorInvB_lb (reg dir data cur old : GName) (j : Nat) (hj : 0 < j) :
    floorInvB (GF := GF) reg dir data cur ∗ floorMem reg old ∗ monoNatLbOwn old j ⊢
      |NC={⊤}=> monoNatLbOwn cur j := by
  iintro ⟨#Hinv, #Hm, #Hb⟩
  iunfold floorInvB at Hinv
  icases Hinv with ⟨%S, #Hi, %hc, #Hs⟩
  iapply ncfupd_bind
  isplitl []
  · iapply inv_nc_acc (show (↑floorRegN : CoPset) ⊆ ⊤ from fun _ _ => CoPset.mem_full) $$ Hi
  iintro ⟨>Ha, Hclose⟩
  iunfold floorMem at Hm
  ihave %ho := ghost_map_lookup $$ Ha Hm
  iapply ncfupd_of_fupd
  imod Hclose $$ [Ha] with -
  · inext; iexact Ha
  ihave ⟨-, #Hco⟩ := Hs $$ %old %ho
  iunfold floorConv at Hco
  icases Hco with ⟨#Hco, -⟩
  imod fupd_mask_mono (show (↑floorRetN : CoPset) ⊆ ⊤ from fun _ _ => CoPset.mem_full)
    $$ (Hco $$ %j %hj Hb) with #Hc
  imodintro; iexact Hc

/-- Reading the spender is possible while live, even before the first
lease-primary call in this generation. -/
theorem spLive_receipt (γ : ServerRaftNames) (k : KVNames) (id : w64) (a reg : GName) (f : Nat) :
    spLive (GF := GF) γ k id a reg f ⊢ |NC={⊤}=> spLive γ k id a reg f ∗
      (⌜f = 0⌝ ∨ ∃ (P : List EntryModel) (old : GName),
        srvRLogLb γ P ∗ floorMem reg old ∗ monoNatLbOwn old P.length ∗ ⌜f = uint.nat (kvClaim k P)⌝) := by
  unfold spLive
  iintro ⟨%live, %stop, #Hi, Ht⟩ Hnc
  iinv Hi with >Hb Hclose
  iunfold spBody at Hb
  icases Hb with (⟨%g, Hs, Ht'⟩ | ⟨#Hcr, -⟩)
  · ihave %he := ghostVar_agree live _ _ _ _ $$ Ht Ht'
    subst g
    iunfold spSaved at Hs
    icases Hs with ⟨Hr, #Hs⟩
    imod Hclose $$ [Hr Ht'] with -
    · inext; iunfold spBody; ileft; iexists f; iframe Ht'
      iunfold spSaved; iframe Hr Hs
    imodintro; iframe Hnc Hs
    iexists live, stop; iframe Hi Ht
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr

end bound
section rmSup
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The running ticket witnesses an upper bound for the generation floor. -/
theorem bornRunRep_floorBound (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) (u j : Nat)
    (r : GName × Ino × Option Nat × GName) (owner : Option GName) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
    dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.running none none u r false owner) ∗
      monoNatLbOwn γf j ⊢ dataRepB c eqD L g γd γf WLb ∗
        ghostVar g.γv (1 : Qp).half (BornPh.running none none u r false owner) ∗ ⌜j ≤ u⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Hrep, Hv, #Hlb⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst] at Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %γt, %γk, %γl, %γh, %γc, %nl, %hf, #HpR, #Hcpy, #H1, #H2, #H3,
    Hcd, Htd, Hcm, Hmr, Hsc, Hdbn, #Hnl, Hpk, #Hps, Htok, Htk, Hc1, Hc2, Hc3, Hlend, Hfr, Hroot⟩, #Hsn, #Hfl⟩
  icases floorCeilB_lb γf γc u j $$ Hfr Hlb with ⟨Hfr, %hle⟩
  iframe Hv
  isplitl; rotate_left
  · ipureintro; exact hle
  iunfold dataRepB
  iexists d
  iframe Hd Hl1 Hl2 Hpv Hrow
  iexists n
  iframe Hn Hpf
  iexists (BornPh.running none none u r false owner)
  iframe Hv'
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst]
  iframe Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
  iframe Hsn Hfl
  isplitr
  · ipureintro; exact hpr
  iexists R, jd, jm, js, i0, hd, hm, hs, γt, γk, γl, γh, γc, nl
  iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hdbn Hnl Hpk Hps Htok Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot
  ipureintro; exact hf

end rmSup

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

/-- The selected ticket has the running half at the recovered backend.
The old member floor converts to the current floor and is bounded by
that ticket even when this open installed a snapshot. -/
theorem memberRestart_floorBound (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (γA : ApplyNames) (ρw old : GName) (s : Loc) (c0 : Nat)
    (γB : BNames) (I J : Ino) (idx : w64) (j : Nat) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    (memberRestartSeam c d bl i π a L γw γd γf γA ρw).TkS s c0 γB I J idx ∗
      floorMem (memberDataNU c d bl i).γr old ∗ monoNatLbOwn old j ⊢ |NC={⊤}=>
        (memberRestartSeam c d bl i π a L γw γd γf γA ρw).TkS s c0 γB I J idx ∗
        ⌜j ≤ uint.nat idx⌝ := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨Htk, #Hmem, #Hlb⟩ Hnc
  by_cases hz : j = 0
  · imodintro; iframe Hnc Htk; ipureintro; omega
  simp only [memberRestartSeam, memberRestartTk]
  icases Htk with ⟨⟨Hrun, #Hrd, #Hcl⟩, #Hdir⟩
  iunfold selectedRestartActiveAt at Hrun
  icases Hrun with ⟨⟨%g, %u, %r, %hx, #Hs, Hv, #Hw⟩, #Hm⟩
  ihave #Hs2 := Hs
  iunfold dataStoreB at Hs2
  icases Hs2 with ⟨#Hinv, -, -, #Hreg⟩
  ihave Hconv := floorInvB_lb _ _ _ _ old j (Nat.pos_of_ne_zero hz) $$ [$Hreg $Hmem $Hlb]
  imod Hconv $$ Hnc with ⟨Hnc, #Hcur⟩
  ihave Hacc := inv_nc_acc (P := dataRepB (memberDataNU c d bl i) sameImage L g γd γf (seamLbStar c d i L γf))
    (Q := token g.γt) (E := ⊤) (N := dataBN) (by simp) $$ Hinv
  imod Hacc $$ Hnc with ⟨Hnc, >Hi, Hclose⟩
  icases bornRunRep_floorBound (memberDataNU c d bl i) sameImage L g γd γf (seamLbStar c d i L γf)
    u j r (some ρw) $$ [$Hi $Hv $Hcur] with ⟨Hi, Hv, %hle⟩
  imod Hclose $$ [Hi] with -
  · inext; iexact Hi
  imodintro; iframe Hnc
  isplitl; rotate_left
  · ipureintro; exact Nat.le_trans hle hx.2.2
  iframe Hrd Hcl Hdir
  iunfold selectedRestartActiveAt; iframe Hm
  iexists g, u, r; iframe Hs Hv Hw
  ipureintro; exact hx

/-- Recover the spender at the claim of the prefix selected by the ticket.
No comparison between a pre-crash database and a recovered snapshot is needed. -/
theorem memberRestart_spender [HasExt reflectExt] (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (γA : ApplyNames) (ρw : GName) (s : Loc) (c0 : Nat)
    (γB : BNames) (I J : Ino) (idx : w64) (γ : ServerRaftNames) (k : KVNames)
    (id : w64) (a' : GName) (f : Nat) (A : List EntryModel) (hA : uint.nat idx = A.length) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    (memberRestartSeam c d bl i π a L γw γd γf γA ρw).TkS s c0 γB I J idx ∗
      srvRLogLb γ A ∗ spLive γ k id a' (memberDataNU c d bl i).γr f ⊢ |NC={⊤}=>
        (memberRestartSeam c d bl i π a L γw γd γf γA ρw).TkS s c0 γB I J idx ∗
        spLive γ k id a' (memberDataNU c d bl i).γr f ∗ ⌜f ≤ uint.nat (kvClaim k A)⌝ := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨Htk, #HA, Hl⟩ Hnc
  imod spLive_receipt γ k id a' (memberDataNU c d bl i).γr f $$ Hl Hnc
    with ⟨Hnc, Hl, (%hz | ⟨%P, %old, #HP, #Hmem, #Hlb, %hf⟩)⟩
  · imodintro; iframe Hnc Htk Hl; ipureintro; omega
  ihave Hbound := memberRestart_floorBound c d bl i π a L γw γd γf γA ρw old s c0 γB I J idx P.length
    $$ [$Htk $Hmem $Hlb]
  imod Hbound $$ Hnc with ⟨Hnc, Htk, %hle⟩
  ihave %hpre := srvRLogLb_prefix γ P A $$ []
  · iframe HP HA
  have hp : P <+: A := by
    rcases hpre with h | h
    · exact h
    · rw [h.eq_of_length_le (by omega)]; exact List.prefix_refl _
  have hb : A.length < 2 ^ 64 := by word
  imodintro; iframe Hnc Htk Hl
  ipureintro; rw [hf]; have := kvClaim_mono_prefix k P A hp hb; word

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
