/- Both clients name one cluster. The reader gets only the proxy's Range
   contract. Ordered then wraps the combined view at the same revision
   counter as the direct workload. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ProxyReadLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy.DoLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy.PromotedLinked

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section
namespace Perennial.EtcdGrove.readproxy

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open EtcdGrove EtcdGrove.etcd_txnlin EtcdGrove.etcd_dist
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy (readProxy)

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext] {GF : BundledGFunctors}

section share
variable [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext] [go.Semantics]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- One cluster view for direct requests, the proxy endpoint, and the remote workload. -/
def nodeShare (G : InM → Prop) (addr : GoString) (eps : List GoString) (proxy : GoString) : IProp GF :=
  iprop(∃ (Γ : DistView) (γr : GName),
    ⌜Γ.auth = false ∧ plainEndpoints eps ∧ plainEndpoint proxy ∧
      errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty ∧ Nonempty (client.WEnv GF)⌝ ∗
    membersAt (Gg := Gg) eps Γ ∗ grpcproxy.proxyAddrAt (G := Gg) proxy Γ.kv ∗
    remoteAddr (Gg := Gg) (kvRG (GF := GF) G (kvSysNs (Gg := Gg) Γ.kv γr gstOfNs) kvEop) addr)

end share

variable [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

abbrev Node.spec (G : InM → Prop) : Prop :=
  ∀ (c : w64) (addr : GoString) (eps : GoSlice) (epsL : List GoString) (proxy : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy ∗
      eps ↦* epsL ∗ levelTok 0 ∗ ⌜threadBound GF ≤ 2 ^ 30⌝ ∗
      nodeShare (Gg := hG.goose_globalGS) G addr epsL proxy }}
    (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy.Node))
      (Val #c)) (Val #addr)) (Val #eps)) (Val #proxy))
  {{ RET #(); True }}

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [NaInvG GF]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [prometheus.PromRegGS GF]
variable [go_etcd_io.etcd.cache.v3.Assumptions]

theorem Node.wp_proof (G : InM → Prop) : Node.spec (GF := GF) (hG := hG) G := by
  intro c addr eps epsL proxy
  wp_start as ⟨Heps, Hlt, %htb, Hpre⟩
  iunfold nodeShare at Hpre
  icases Hpre with ⟨%Γ, %γr, %Hp, #Hm, #Hproxy, #Hra⟩
  obtain ⟨hauth, hpl, hproxy, hAs, hV⟩ := Hp
  ihave #Pkr : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote $$ []
  · iPkgInit
  ihave #Hrp : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote $$ []
  · iPkgInit
  ihave #Pes : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Ptl : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Hsn : sortNamesOk (GF := GF) $$ []
  · iapply sortNamesOk_of_init hAs
    isplitl [] <;> iPkgInit
  iapply fupd_wp
  imod ownSlice_persist _ _ _ $$ Heps with #Heps
  imod (revSeen_0 (GF := GF) γr) with #HR0
  imodintro
  wp_auto
  wp_apply zap.NewNop.wp_proof as %lg #Hlg
  -- (#102) nobody stores to grpc's `EnableTracing` any more: the package's fact
  ihave #Htracing : tracingOff (GF := GF) $$ []
  · iapply _root_.Perennial.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.tracingOff_of_init
    iPkgInit
  wp_apply (etcdstart.wp_NewClientsO eps epsL lg (Classical.choice hV) htb hpl) $$ [$Hlt]
    as %cl %cerr ⟨Hlt, Hcl⟩
  · iframe #
  icases Hcl with (⟨%Hcerr, Hkf⟩ | %Hcfail)
  rotate_left
  · -- no client: `Node` returns
    obtain ⟨Hcerr, -⟩ := Hcfail
    cases cerr with
    | nil => exact absurd rfl Hcerr
    | ok ei => ?_
    wp_auto
    iapply HΦ; itrivial
  subst Hcerr
  iunfold EtcdGrove.kvFieldO at Hkf
  icases Hkf with ⟨%api, HKV, #Hobj, -⟩
  ihave #Hkv := isKv_of_objAt api epsL Γ hauth $$ [Hobj Hm]
  · iframe #
  ihave #HkvW := EtcdGrove.client.isKv_W api Γ.kv none false $$ Hkv
  ihave #Hraw := client.kvViewRaw_law_holds api ⟨go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty, #api⟩ Γ.kv none false rfl
    $$ [Pcli HkvW]
  · iframe #
  wp_auto
  wp_apply zap.NewNop.wp_proof as %rlg #Hrlg
  wp_apply (etcdstart.wp_NewClient proxy rlg (Classical.choice hV) hproxy htb) $$ [$Hlt]
    as %rd %rerr ⟨Hlt, Hrd⟩
  · iframe #
  icases Hrd with (⟨%Hrerr, Hrd, -, -⟩ | %Hrfail)
  rotate_left
  · obtain ⟨Hrerr, -⟩ := Hrfail
    cases rerr with
    | nil => exact absurd rfl Hrerr
    | ok ei => ?_
    wp_auto
    iapply HΦ; itrivial
  subst Hrerr
  ihave ⟨%rapi, #Hrf, #Hro, Hrpc⟩ :=
    proxyClient_of_new rd proxy (Classical.choice hV) Γ.kv $$ [$Hrd $Hproxy]
  wp_auto
  wp_alloc p as Hp
  wp_auto
  iStructNamed Hp
  ipersist KV
  ipersist reads
  ihave #Hdir := Hraw
  iunfold client.kvViewAt at Hdir
  icases Hdir with ⟨-, -, -, #Hdo, -⟩
  ihave #Hroute := EtcdGrove.readproxy.readProxy.Do.wp_proof p (client.kvIfaceOf api) rapi proxy Γ.kv none false $$ [Hrpc]
  · iframe Hrpc
    iframe #
  ihave #Hview := kvViewAt_promoted p (client.kvIfaceOf api) Γ.kv none false $$ []
  · iframe #
  haveI : ThreadBoundLe GF (2 ^ 30) := ⟨htb⟩
  wp_apply (kvremote.wp_Ordered c (readProxyIface p) Γ.kv none false (revSeen (GF := GF) γr))
    as %r #Hr
  · iframe #
  ipersist HKV
  ihave #Hkc : kvCliNs (GF := GF) cl Γ.kv (revSeen (GF := GF) γr) $$ []
  · iunfold kvCliNs
    iexists r
    iframe #
    iExactEq Hr
    rfl
  ipersist cli
  wp_apply (kvremote.wp_Codec G (sysNs Γ.kv γr) kvEop) as %cd #Hcd
  wp_apply EtcdGrove.remote.wp_ServeClient (RBase.svc (Gg := hG.goose_globalGS) (kvR G (sysNs Γ.kv γr) kvEop)) c addr _ _
    cd _ (fun sys => iprop(⌜sys = interface.mkOk
      (go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty) #cl⌝ ∗ levelTok 0)) $$ [Hlt]
    as ⟨⟩
  iframe #
  isplitr [Hlt]
  · iapply remoteAddr_kvRG
    iexact Hra
  isplitr [Hlt]
  · iapply codecOk_wireOk $$ Hcd
  isplitr [Hlt]
  · -- the operation: `txnwork.Call` through the view
    iapply opMaybe_svcOp
    unfold opMaybe
    iintro %sys %xv %x %Ψ
    iintro !> %Φr ⟨⟨%Hsys, Hlt⟩, Hiv, Hupd, -⟩ HΦr
    subst Hsys
    isimp only [kvR] at Hiv
    icases Hiv with ⟨%y, %Hxv, #Hy⟩
    subst Hxv
    wp_auto
    wp_apply (wp_callSlotNs kvremote.wp_Call_ns hAs cl Γ.kv γr y x Ψ) $$ [$Ptl $Pcli $Hlt $Hy $Hkc $Hsn $Hupd]
      as %v ⟨Hlt, Hv⟩
    iapply HΦr
    dsimp only
    iframe Hlt
    isplitr
    · ipureintro; rfl
    iExactEq Hv
    rfl
  · -- the client's system: the client
    iintro %Φr HΦr
    wp_auto
    iapply HΦr
    iframe Hlt
    ipureintro; rfl

end Perennial.EtcdGrove.readproxy
