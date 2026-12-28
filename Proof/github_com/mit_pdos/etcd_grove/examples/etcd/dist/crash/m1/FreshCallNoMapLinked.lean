/-
**`NewServer` at a member's first start with no initial cluster** (`p2-su-mlaw`, 2026-12-24): what `embed.StartEtcd` calls when it
found the member initialized (`wal.Unsaved` not `(true, nil)`: a crash tore the first `Save`). `bootstrap` fails
(`fresh_callWriterNoMapRd`), and `NewServer` logs and returns its error: `X04.fresh_callNoMapE`, `freshCall.law` at `im = false`.
Linking tier.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshStepLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.BootFreshNoMapLinked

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

/-- **`NewServer` when `bootstrap` only fails**: the error logged and returned. -/
theorem NewServer.wp_proofFail [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] {GF : BundledGFunctors}
    [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (Er : GoInterface → IProp GF) [hA : ErrAny Er] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (P : IProp GF)
    (hB : P ⊢ ∀ Φ : val → IProp GF, (∀ (b : Loc) (err : GoInterface), threadTok ∗ Er err -∗ Φ (PairV #b #err)) -∗
      WP (App (Val (@! bootstrap)) (Val #cfg)) {{ Φ }})
    (h0 : zap.Logger.Error.spec (GF := GF) (hG := hG)) (h1 : zap.Error.spec (GF := GF) (hG := hG)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗ P }}
      (App (Val (@! NewServer)) (Val #cfg))
    {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err); ⌜srv = null⌝ ∗ Er err ∗ threadTok }} := by
  wp_start as ⟨#Hzlg, HP⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_apply hB $$ HP as %b %err ⟨Htok, He⟩
  ihave %Herr := hA.ne err $$ He
  cases err with
  | nil => exact absurd rfl Herr
  | ok ei => ?_
  wp_auto
  wp_apply h1 as %f -
  wp_apply wp_slice_literal (l := [f])
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply h0
  · iexact Hzlg
  iapply HΦ
  iframe He Htok
  ipureintro; rfl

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

/-- **`NewServer` at a first start, without the initial cluster**: an error `Er` holds of. -/
theorem fresh_callNoMapE (a : Inputs) (Er : GoInterface → IProp etcdDistGF) (lm : lease.Mode) (Addr : IProp etcdDistGF)
    (withRaft : Bool) (rb : Bool) (Hd : d.WellFormed) (Henv : EtcdEnv d)
    (hSO : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm)
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx)
    (hA : ErrAny (hG := ⟨G, atCtx L⟩) Er)
    (hWalkE : ∀ (lw γil : GName) (γkv : srvApi.KVSNames),
      fresh_callWriter.specNoMapErr c d bl i (pinInputs a) transport.tlsNone Er lw γil γkv L) :
    freshCall.law c d bl i a Er lm Addr withRaft L false rb := by
  let R := member c d bl i (pinInputs a)
  have hCfg : cfgOk.law R d i := facadeL_cfgOk c d bl i (image c d bl) ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ (W64 0)
    (extra c d bl i (pinInputs a))
  intro cv lg
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩
  intro HEnvOff
  obtain ⟨Hcok, -, -⟩ := hSO
  iintro #Hpkg #Hzlg #Hcfg - #Hcf - Htok
  simp only [memberClOk, memberClD, memberClOf] at Hcok
  obtain ⟨-, -, -, -, hc0, hch, hlog, -, hklg, -, -, -, -⟩ := Hcok
  iintro Hcode
  ihave ⟨Hcode, -⟩ := spenderRun_split _ ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i))
    lm hklg $$ Hcode
  ihave Hfresh : codeFresh R ⟨fl, lctx, nh, gs, th, cr⟩ $$ [Hcode]
  · iExactEq Hcode; rfl
  iunfold codeFresh at Hfresh
  icases Hfresh with ⟨%γw, %γds, %γc, %γmt, %γma, %γh, %γp, %γcl, %γst, %γr, %x, %dd0, Hws, Hds, #Hmi, Hbpre,
    -, -, -, -, Hreg, -, -⟩
  iunfold etcdstart.clusterFacts at Hcf
  icases Hcf with ⟨#Hsrl0, -, -, -, -, #Hkv0, -⟩
  simp only [memberClD, memberClOf]
  iunfold configRepr at Hcfg
  icases Hcfg with ⟨%m, %Hm', -⟩
  obtain ⟨hm, Hcv⟩ := Hm'
  generalize hcl' : cv.Cluster' = cl at Hcv
  subst Hcv
  iunfold server.newServerAt
  iintro %cfg %Φ' #Hsc HΦ'
  iunfold server.srvCfgIs at Hsc
  icases Hsc with ⟨%o, %cluster, %token, %pu, %cu, %fgp, %bch, %Hsc, #Hcl, -, -, #Hfg, -, -⟩
  obtain ⟨Hcfgeq, HoOk, Hfgp, Hct⟩ := Hsc
  iunfold server.srvCfgCluster at Hcl
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases Hcl with %hM
  obtain ⟨rfl, rfl⟩ := hM
  generalize hcfg : memberCfgAt (configOf d m cl) lg o null go!"" pu cu (server.gateI fgp) = cfg0 at Hcfgeq
  subst Hcfgeq
  have hCfgOk : R.cfgOk cfg := by subst hcfg; exact hCfg m cl lg null pu cu (server.gateI fgp) hm
  have hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' := by subst hcfg; exact srvWalDirOf_lit _
  have HnL : m.name.length ≤ 200 := by
    have h := Hd.members.2.2.2.2 m (List.mem_of_getElem? hm); unfold typed.maxNameLen at h; exact h
  have hfits : Fs.DirFits cfg.DataDir' := by subst hcfg; exact dirFits_memberDataDir m.name HnL
  have hnew : cfg.NewCluster' = true := by subst hcfg; rfl
  have hmap : cfg.InitialPeerURLsMap' = null := by subst hcfg; rfl
  have hbco : bootCfgOk cfg := by subst hcfg; exact bootCfgOk_ofQ _ Hd.quota_le rfl rfl rfl HoOk.noTLS rfl rfl rfl
  have hlg : cfg.Logger' = lg := by subst hcfg; rfl
  have htn : transport.tlsNone cfg.PeerTLSInfo' := by subst hcfg; exact HoOk.noTLSN
  have hfge : cfg.ServerFeatureGate' = server.gateI fgp := by subst hcfg; rfl
  clear hcfg
  have HwbN : (2 ^ 48 - 1) + 7 + bootWB ≤ backend.wbInit := by unfold bootWB backend.wbInit; omega
  -- raft's and the store's names at the generation's registry
  ihave #Hsrl : srvRaftLogInv ⟨{ c.γ with reg := γr }, [], W64 0⟩ $$ []
  · iapply (srvRaftLogInv_reg c.γ γr); iexact Hsrl0
  ihave #Htp : srvTermPos (GF := etcdDistGF) c.γ.cl $$ []
  · iapply (srvRaftLogInv_termPos srvTermPos_of_cluster_holds ⟨c.γ, [], W64 0⟩); iexact Hsrl0
  icases (kvInv_mt ⟨c.γ, [], W64 0⟩ c.γk) $$ Hkv0 with %hmt
  imod (dghostVar_alloc (GF := etcdDistGF) (none : Option SrvLate)) with ⟨%lw, Hlw⟩
  ihave ⟨HlwB, HlwK⟩ := dghostVar_halves lw (none : Option SrvLate) $$ Hlw
  imod (dghostVar_alloc (GF := etcdDistGF) false) with ⟨%γil, Hil⟩
  ihave ⟨HilB, -⟩ := dghostVar_halves γil false $$ Hil
  let rd : ReadNames := ⟨0, 0, 0, 0, 0, 0, ⟨{ c.γ with reg := γr }, [], W64 0⟩, c.γk⟩
  letI : MemStorReg etcdDistGF := ⟨γr⟩
  have hW := hWalkE lw γil ⟨0, 0, 0, 0⟩ cfg { c.γ with reg := γr } (2 ^ 48 - 1) rd 0
    (fun _ => iprop(True)) γw γds γc γmt γma γp γst dd0 rfl ⟨hc0, hch, hlog, hmt⟩ hCfgOk rfl hwd hnew hmap hfits htn
  ihave HLB : (crLink (GF := etcdDistGF) rd lw 0 γil).B $$ [HlwB HilB]
  · simp only [crLink, writerLink, writeLink, revisionLink, srvLink_B, ilTLink]
    iframe HlwB HilB
  ihave #Pesrv : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  let P : IProp etcdDistGF := iprop(∀ Φ : val → IProp etcdDistGF,
    (∀ (b : Loc) (err : GoInterface), threadTok ∗ Er err -∗ Φ (PairV #b #err)) -∗
      WP (App (Val (@! bootstrap)) (Val #cfg)) {{ Φ }})
  haveI := hA
  iapply (NewServer.wp_proofFail Er cfg P (by iintro H; iexact H) zap.Logger.wp_Error zap.wp_Error) $$ [Htok Hws Hds Hbpre Hreg HLB HlwK]
  · iframe Pesrv
    isplitr
    · rw [hlg]; iExactEq Hzlg; rfl
    isimp only [P]
    iintro %Φ HΦ
    iapply hW $$ [Htok Hws Hds Hbpre Hreg HLB HlwK]
    rotate_left
    · iintro !> %b %err H
      iapply HΦ $$ H
    iframe Htok Htp Hsrl HLB HlwK Hds Hmi Hbpre Hws
    isplitr
    · iPkgInit
    isplitr
    · ipureintro; exact ⟨hbco, HwbN, Henv.disk.1, Henv.disk.2⟩
    isplitr
    · rw [hlg]; iExactEq Hzlg; rfl
    isplitr
    · iright; rw [hfge]; iExactEq Hfg; rfl
    isplitr
    · ipureintro; exact HEnvOff
    isplitl
    · iExactEq Hreg; rfl
    iintro %_; itrivial
  iintro !> %srv %err ⟨%Hn, He, Htok⟩
  iapply HΦ'
  ileft
  iframe He Htok
  ipureintro; exact Hn

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
