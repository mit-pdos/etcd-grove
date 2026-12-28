/-
**The first start's `NewServer` step from its calls** (`p2-su-mlaw`, 2026-12-24): `X04.fresh_lawE_of`, `newServer.lawE` at `.fresh`
from the two calls of `NewServer` (`fresh_callE` with the initial cluster; without it, `hF`), and `X04.fresh_law_of`, the old
`newServerFresh.law`, from the first alone. `wal.Exist` and `wal.Unsaved` only read the unborn store (`walProbeU`). Linking tier.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshCallLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.NewServerLawE

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04

open go_etcd_io.etcd.server.v3.etcdserver.cindex WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

variable [π : NetProtoGS]

/-- What a first start's code holds, with the lease spender's run. -/
abbrev codeFreshSp (a : Inputs) (lm : lease.Mode) (L : GooseLocalGS etcdDistGF) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  if lm = .revocable then iprop(codeFresh (member c d bl i (pinInputs a)) L ∗
      spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i)))
    else codeFresh (member c d bl i (pinInputs a)) L

/-- The unborn WAL store, taken out and given back. -/
theorem codeFreshSp_probe (a : Inputs) (lm : lease.Mode) (L : GooseLocalGS etcdDistGF) :
    codeFreshSp c d bl i a lm L ⊢ ∃ γw : GName, ((member c d bl i (pinInputs a)).FW L).walProbeU γw ∗
      (((member c d bl i (pinInputs a)).FW L).walProbeU γw -∗ codeFreshSp c d bl i a lm L) := by
  have h : codeFresh (member c d bl i (pinInputs a)) L ⊢ ∃ γw : GName, ((member c d bl i (pinInputs a)).FW L).walProbeU γw ∗
      (((member c d bl i (pinInputs a)).FW L).walProbeU γw -∗ codeFresh (member c d bl i (pinInputs a)) L) := by
    iintro H
    iunfold codeFresh at H
    icases H with ⟨%γw, %γds, %γc, %γmt, %γma, %γh, %γp, %γcl, %γst, %γr, %x, %dd0, Hw, H⟩
    iexists γw
    iframe Hw
    iintro Hw
    iunfold codeFresh
    iexists γw, γds, γc, γmt, γma, γh, γp, γcl, γst, γr, x, dd0
    iframe Hw H
  unfold codeFreshSp
  split
  · iintro ⟨H, Hs⟩
    icases h $$ H with ⟨%γw, Hw, H⟩
    iexists γw
    iframe Hw Hs
    iexact H
  · exact h

/-- A store whose first `Save` a crash tore is a probe again: the witness of the tear is dropped. -/
theorem walProbeU_of_walHardU (ℓ : WalU.WalLoc) (L : GooseLocalGS etcdDistGF) (γw : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
    WalU.walHardU (GF := etcdDistGF) ℓ γw ⊢ WalU.walProbeU ℓ γw := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  iintro H
  iunfold WalU.walHardU at H
  icases H with ⟨%a, %i, %m, %x, %h, Hsi, Hai, Hak, Hv, Hh, -⟩
  iunfold WalU.walProbeU
  iexists (i, true, m, x)
  iframe Hh
  iunfold WalU.walStoreAt
  iexists a
  iframe Hsi Hai Hak Hv
  ipureintro; exact h

/-- **`wal.Exist` on a first start's code**: it is given back; at `true`, the store is one `Unsaved` may read. -/
theorem fresh_exist (a : Inputs) (lm : lease.Mode) (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx)
    (m : Member) (cl : GoSlice) (hm : d.members[i]? = some m) (X : IProp etcdDistGF) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ X ∗ codeFreshSp c d bl i a lm L ⊢
    ∀ Φ : val → IProp etcdDistGF, (∀ rb : Bool, ((X ∗ codeFreshSp c d bl i a lm L) ∧ (⌜rb = true⌝ -∗ X ∗
          ∃ γw : GName, WalU.walSeenU (hG := hG) (memberWalLoc (memberNameD d i)) γw ∗
            (((member c d bl i (pinInputs a)).FW L).walProbeU γw -∗ codeFreshSp c d bl i a lm L))) -∗ Φ #rb) -∗
      WP (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #(server.memberWalDir (configOf d m cl)))) {{ Φ }} := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩
  have hCfg := facadeL_cfgOk c d bl i (image c d bl) ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ (W64 0)
    (extra c d bl i (pinInputs a)) m cl null null slice.nil slice.nil GoInterface.nil hm
  iintro ⟨#Pwal, HX, H⟩ %Φ HΦ
  icases codeFreshSp_probe c d bl i a lm ⟨fl, lctx, nh, gs, th, cr⟩ $$ H with ⟨%γw, Hws, H⟩
  have hE := WalU.walU_exist_spec (G := G) (fun L0 => by
        letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩
        intro _ _ _ _
        exact walfs.wal.wp_ExistFree walCodec walSrvMr)
      (memberWalLoc (memberNameD d i)) ⟨fl, lctx, nh, gs, th, cr⟩ rfl
      (memberCfg (configOf d m cl) null null slice.nil slice.nil GoInterface.nil) hCfg.2 γw
  rw [show (memberCfg (configOf d m cl) null null slice.nil slice.nil GoInterface.nil).DedicatedWALDir' =
    server.memberWalDir (configOf d m cl) from rfl] at hE
  iapply hE $$ [Hws]
  · iframe Pwal
    iExactEq Hws; rfl
  iintro !> %rb Hws
  iapply HΦ
  isplit
  · iframe HX
    iapply H
    ihave Hp := WalU.walProbeU_of_exist (hG := hG) (memberWalLoc (memberNameD d i)) γw rb $$ [Hws]
    · iExactEq Hws; rfl
    iExactEq Hp; rfl
  iintro %hrb
  icases Hws with (⟨%h, -⟩ | ⟨-, Hs⟩)
  · exact absurd (h.symm.trans hrb) (by decide)
  iframe HX
  iexists γw
  iframe H
  iExactEq Hs; rfl

/-- **`wal.Unsaved` on it**: the code back, at any answer. -/
theorem fresh_unsaved (a : Inputs) (lm : lease.Mode) (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx)
    (m : Member) (cl : GoSlice) (hm : d.members[i]? = some m) (lg : Loc) (X : IProp etcdDistGF) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗ X ∗
      (∃ γw : GName, WalU.walSeenU (hG := hG) (memberWalLoc (memberNameD d i)) γw ∗
        (((member c d bl i (pinInputs a)).FW L).walProbeU γw -∗ codeFreshSp c d bl i a lm L)) ⊢
    ∀ Φ : val → IProp etcdDistGF, (∀ (u : Bool) (e : GoInterface), X ∗ codeFreshSp c d bl i a lm L -∗ Φ (PairV #u #e)) -∗
      WP (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #lg))
        (Val #(server.memberWalDir (configOf d m cl)))) {{ Φ }} := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩
  have hCfg := facadeL_cfgOk c d bl i (image c d bl) ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ (W64 0)
    (extra c d bl i (pinInputs a)) m cl lg null slice.nil slice.nil GoInterface.nil hm
  iintro ⟨#Pwal, #Hlg, HX, ⟨%γw, Hs, H⟩⟩ %Φ HΦ
  have hU := WalU.walU_unsaved_spec (G := G) (fun L0 => by
        letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩
        intro _ _ _ _
        exact walfs.wal.wp_Unsaved walSrvMr walSrvU walSrvU_ok walSrvU_snapCoh wal_decEnvSupply)
      (memberWalLoc (memberNameD d i)) ⟨fl, lctx, nh, gs, th, cr⟩ rfl
      (memberCfg (configOf d m cl) lg null slice.nil slice.nil GoInterface.nil) hCfg.2 γw
  rw [show (memberCfg (configOf d m cl) lg null slice.nil slice.nil GoInterface.nil).DedicatedWALDir' =
    server.memberWalDir (configOf d m cl) from rfl,
    show (memberCfg (configOf d m cl) lg null slice.nil slice.nil GoInterface.nil).Logger' = lg from rfl] at hU
  iapply hU $$ [Hs]
  · iframe Pwal
    isplitr
    · iExactEq Hlg; rfl
    iExactEq Hs; rfl
  iintro !> %u %e Hs
  iapply HΦ
  iframe HX
  iapply H
  icases Hs with (⟨-, Hs⟩ | ⟨-, Hs⟩)
  · ihave Hp := WalU.walProbeU_of_walSeenU (hG := hG) (memberWalLoc (memberNameD d i)) γw $$ [Hs]
    · iExactEq Hs; rfl
    iExactEq Hp; rfl
  · ihave Hp := walProbeU_of_walHardU (memberWalLoc (memberNameD d i)) _ γw $$ [Hs]
    · iExactEq Hs; rfl
    iExactEq Hp; rfl

/-- **One call of `NewServer` at a first start** (`fresh_callE`'s statement), with or without the initial cluster (`im`), after
`Exist` answered `rb`. -/
abbrev freshCall.law (a : Inputs) (Er : GoInterface → IProp etcdDistGF) (lm : lease.Mode) (Addr : IProp etcdDistGF)
    (withRaft : Bool) (L : GooseLocalGS etcdDistGF) (im rb : Bool) : Prop :=
  ∀ (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc),
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    EtcdVerifyOff (GF := etcdDistGF) →
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗
      memberDistFacts c d bl i Addr -∗
      etcdstart.clusterFacts (memberClD c d bl).γ (memberClD c d bl).γk (memberClD c d bl).issued
        (memberClD c d bl).cnt (memberClD c d bl).wn (memberClD c d bl).fs (memberClD c d bl).gen -∗
      noProxyEnv (hG := hG) -∗ threadTok -∗ codeFreshSp c d bl i a lm L -∗
      server.newServerAt Er
        (fun srv ρ E₀ γl => builtPinned c d bl i π a L srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) lm γl)
        (fun _ => True) cv lg (d.members.map peerOf) (Robust.serveMemberAt c d.cfg.auth withRaft) im rb)

/-- **Law (4) at a first start, for either start code**, from the two calls. -/
theorem fresh_lawE_of (a : Inputs) (Er : GoInterface → IProp etcdDistGF) (lm : lease.Mode) (Addr : IProp etcdDistGF)
    (withRaft : Bool) (L : GooseLocalGS etcdDistGF)
    (hT : ∀ rb, freshCall.law c d bl i a Er lm Addr withRaft L true rb)
    (hF : freshCall.law c d bl i a Er lm Addr withRaft L false true) :
    Robust.MemberDiskI.newServer.lawE (ImgR.IB (memberGuarded c d bl i π a)) c d bl i lm d.cfg.auth Addr withRaft L Er .fresh := by
  intro γm cv lg hL h3
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro hv
  iintro #Hpkg #Hzlg #Hcfg Hdf #Hcf Hcode
  ihave %Hm : ⌜∃ m cl, d.members[i]? = some m ∧ cv = configOf d m cl⌝ $$ []
  · iunfold configRepr at Hcfg
    icases Hcfg with ⟨%m, %Hm', -⟩
    ipureintro; exact ⟨m, cv.Cluster', Hm'.1, Hm'.2⟩
  obtain ⟨m, cl, hm, rfl⟩ := Hm
  iunfold server.nsStepE
  iintro Hnp Htok
  ihave #Pwal : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  let X : IProp etcdDistGF := iprop(isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
      zapLoggerOk lg ∗ configRepr (configOf d m cl) d i ∗ memberDistFacts c d bl i Addr ∗
      etcdstart.clusterFacts (memberClD c d bl).γ (memberClD c d bl).γk (memberClD c d bl).issued
        (memberClD c d bl).cnt (memberClD c d bl).wn (memberClD c d bl).fs (memberClD c d bl).gen ∗
      noProxyEnv (hG := hG) ∗ threadTok : IProp etcdDistGF)
  let C : IProp etcdDistGF := iprop(isPkgInit pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ X ∗ codeFreshSp c d bl i a lm L)
  let Cs : IProp etcdDistGF := iprop(isPkgInit pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗ X ∗
    ∃ γw : GName, WalU.walSeenU (hG := hG) (memberWalLoc (memberNameD d i)) γw ∗
      (((member c d bl i (pinInputs a)).FW L).walProbeU γw -∗ codeFreshSp c d bl i a lm L))
  have hCall : ∀ im rb, freshCall.law c d bl i a Er lm Addr withRaft L im rb →
      C ⊢ server.newServerAt Er
        (fun srv ρ E₀ γl => (ImgR.IB (memberGuarded c d bl i π a)).built γm L .fresh srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) lm γl)
        (fun _ => True) (configOf d m cl) lg (d.members.map peerOf) (Robust.serveMemberAt c d.cfg.auth withRaft) im rb := by
    intro im rb h
    have h := h (configOf d m cl) lg hv
    simp only [C, X]
    iintro ⟨-, ⟨#H1, #H2, #H3, H4, #H5, #H6, H7⟩, H8⟩
    ihave H := h $$ H1 H2 H3 H4 H5 H6 H7 H8
    iExactEq H; rfl
  have hS := server.nsStepE_of Er
    (fun srv ρ E₀ γl => (ImgR.IB (memberGuarded c d bl i π a)).built γm L .fresh srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) lm γl)
        (fun _ => True) (configOf d m cl) lg (d.members.map peerOf) (Robust.serveMemberAt c d.cfg.auth withRaft) C Cs ?_ ?_ (fun rb => hCall _ _ (hT rb)) (hCall _ _ hF)
  · iapply hS
    isimp only [C, X]
    iframe Pwal Hpkg Hzlg Hcfg Hdf Hcf Hnp Htok
    iExactEq Hcode; rfl
  · simp only [C, Cs, X]
    iintro ⟨#P, ⟨Hp, #Hz, HX⟩, H⟩ %Φ HΦ
    iapply (fresh_exist c d bl i a lm L hL m cl hm X) $$ [Hp HX H]
    · isimp only [X]
      iframe P Hp Hz HX H
    iintro %rb H
    iapply HΦ
    isplit
    · icases H with ⟨H, -⟩
      iframe P
      iExactEq H; rfl
    iintro %h
    icases H with ⟨-, H⟩
    ihave H := H $$ %h
    isplitr
    · iexact P
    isplitr
    · iexact Hz
    iExactEq H; rfl
  · simp only [C, Cs]
    iintro ⟨#P, #Hz, H⟩ %Φ HΦ
    iapply (fresh_unsaved c d bl i a lm L hL m cl hm lg X) $$ [H]
    · iframe P Hz H
    iintro %u %e H
    iapply HΦ
    iframe P
    iExactEq H; rfl

/-- **The old law**, from the call with the initial cluster, `err ≠ nil` of the error. -/
theorem fresh_law_of (a : Inputs) (lm : lease.Mode) (Addr : IProp etcdDistGF) (withRaft : Bool)
    (hT : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      ∀ rb, freshCall.law c d bl i a (errNe (GF := etcdDistGF)) lm Addr withRaft L true rb) :
    newServerFresh.law (ImgR.IB (memberGuarded c d bl i π a)) c d bl i lm d.cfg.auth Addr withRaft := by
  intro L γm cv lg hL h3
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro hv
  iintro #Hpkg #Hzlg #Hcfg Hdf #Hcf Hcode
  ihave %Hm : ⌜∃ m cl, d.members[i]? = some m ∧ cv = configOf d m cl⌝ $$ []
  · iunfold configRepr at Hcfg
    icases Hcfg with ⟨%m, %Hm', -⟩
    ipureintro; exact ⟨m, cv.Cluster', Hm'.1, Hm'.2⟩
  obtain ⟨m, cl, hm, rfl⟩ := Hm
  iapply server.nsStep1_toB
  iunfold server.nsStep1
  iintro #Hnp Htok %Φ HΦ
  ihave #Pwal : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  iapply (fresh_exist c d bl i a lm L hL m cl hm iprop(True)) $$ [Hcode]
  · iframe Pwal
    isplitr
    · ipureintro; trivial
    iExactEq Hcode; rfl
  iintro %rb H
  icases H with ⟨⟨-, H⟩, -⟩
  iapply HΦ
  ihave H := (hT L hL h3 rb (configOf d m cl) lg hv) $$ Hpkg Hzlg Hcfg Hdf Hcf Hnp Htok H
  iExactEq H; rfl

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
