/- Lean-first (no Rocq counterpart); #102 item 7, 2026-12-22.

The proof of `RunNaming`: a client of the cluster (`newClient`), the workload's state over its prefix (`nm_start`), the
manager's watch channel and the resolver, opened before any update (`NmNow.start`), the updates (`namingWrites`), the
channel read to the last one (`namingCollect`), and the checks, all over one state of the service's KV read at the end
(`nmEnv_now`), of which every state behind a `List` or a report is a past one.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunNaming
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchClientDist
public import Spec.go_etcd_io.etcd.client.v3.Client__Close
public import Spec.strconv.Itoa
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.WatchWorkDefs
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingWrites
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingCollect
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingHistory
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingFind
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingHas
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingConn__UpdateState
public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.NewManager
public import Spec.go_etcd_io.etcd.client.v3.naming.endpoints.endpointManager__NewWatchChannel
public import Spec.go_etcd_io.etcd.client.v3.naming.resolver.NewBuilder
public import Spec.go_etcd_io.etcd.client.v3.naming.resolver.builder__Build
public import Spec.go_etcd_io.etcd.client.v3.naming.resolver.builder__Scheme
public import Spec.go_etcd_io.etcd.client.v3.naming.resolver.resolver__Close
public import Perennial.Spec.time.AfterFunc
public import Perennial.Spec.time.Timer__Stop
public import Perennial.Proof.context.Link
public import Perennial.Proof.context.Results
public import Perennial.Proof.sync.Link
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist naming go_etcd_io.etcd.client.v3.naming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 8192 in
theorem RunNaming.wp_proof
    (wp_newClient : newClient.spec (GF := GF) (hG := hG))
    (wp_ended : ended.spec (GF := GF) (hG := hG))
    (wp_Watch : Watch_dist.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_NewManager : NewManager.spec (GF := GF) (hG := hG))
    (wp_NewWatchChannel : naming.endpointManager.NewWatchChannel.spec (GF := GF) (hG := hG))
    (wp_NewBuilder : naming.NewBuilder.spec (GF := GF) (hG := hG))
    (wp_Scheme : naming.builder.Scheme.spec (GF := GF) (hG := hG))
    (wp_Build : naming.builder.Build.spec (GF := GF) (hG := hG))
    (wp_rClose : naming.resolver.Close.spec (GF := GF) (hG := hG))
    (wp_UpdateState : namingConn.UpdateState.spec (GF := GF) (hG := hG))
    (wp_namingWrites : namingWrites.spec (GF := GF) (hG := hG))
    (wp_namingCollect : namingCollect.spec (GF := GF) (hG := hG))
    (wp_namingHistory : namingHistory.spec (GF := GF) (hG := hG))
    (wp_namingFind : namingFind.spec (GF := GF) (hG := hG))
    (wp_namingHas : namingHas.spec (GF := GF) (hG := hG))
    (wp_AfterFunc : time.AfterFunc.spec (GF := GF) (hG := hG))
    (wp_Stop : time.Timer.Stop.spec (GF := GF) (hG := hG))
    (wp_Itoa : EtcdGrove.strconv.Itoa.spec (GF := GF) (hG := hG))
    (wp_Close : EtcdGrove.Client.Close.spec (GF := GF) (hG := hG)) :
    RunNaming.spec (GF := GF) (hG := hG) := by
  intro π eps addrs ready hV Htb hpl hAs
  wp_start as ⟨Hlt, #Heps, #Hready, Hsh⟩
  iunfold namingShare at Hsh
  icases Hsh with ⟨%Γ, %γr, %γ, %γh, %σ₀, %Hfacts, #Hms, #Hkv, #Hpfx, #Hl0, Hhalf⟩
  obtain ⟨Hauth, h0⟩ := Hfacts
  imod (nm_start Γ.kv γ γh σ₀ h0 γr) $$ Hpfx Hkv Hl0 Hhalf with ⟨%N, #Henv, #Hlaw, #HAU, Hsent⟩
  ihave #Pdc : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pep : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.naming.endpoints $$ []
  · iPkgInit
  ihave #Prs : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.naming.resolver $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Pstr : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hcci := _root_.Perennial.context.isClosedchanInit_of_init $$ Pctx
  ihave #Hce := ctxErrClientAllW_of wp_ErrAny hAs $$ Pctx
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  -- the defer chain, empty
  ihave ⟨%dv, defer, #Hdv⟩ : iprop(∃ dv : GoFunc, defer ↦ dv ∗
      □ (∀ Ψ : val → IProp GF, ▷ Ψ #() -∗ WP (App (Val #dv) (Val #())) {{ Ψ }})) $$ [defer]
  · iexists _
    iframe defer
    iintro !> %Ψ HΨ
    wp_auto
    (try iexact HΨ)
  imod (auth.modeTag_alloc (GF := GF) auth.AuthMode.off) with ⟨%tg, #Htg⟩
  wp_apply (wp_newClient eps addrs (tableWEnv Γ addrs tg (Classical.choice hV)) Htb hpl) $$ [$Hlt]
    as %cl %cerr ⟨Hlt, Hcl⟩
  · iframe #
  icases Hcl with (⟨%Hcerr, #Hnc, -, #Hnp, -⟩ | %Hcfail)
  rotate_left
  · obtain ⟨Hcerr, -⟩ := Hcfail
    cases cerr with
    | nil => exact absurd rfl Hcerr
    | ok ei => ?_
    wp_auto
    wp_apply wp_ended as %r -
    (try wp_auto)
    wp_apply Hdv
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Hcerr
  ihave #Hcore := clientCoreAt_of_new cl addrs (tableWEnv Γ addrs tg (Classical.choice hV)) $$ [Hnc Hnp]
  · iframe #
  ihave ⟨%api, #Hkvc⟩ := kvClient_of_new cl addrs (tableWEnv Γ addrs tg (Classical.choice hV)) Γ $$ [Hnc Hnp Hms]
  · iframe #
  ihave #Hkc := kvCallsAt_of_kvClientAt cl api addrs _ Γ Hauth $$ Hkvc
  ihave #Hcli : namingCli cl api Γ.kv false $$ []
  · iunfold kvCallsAt at Hkc
    iunfold namingCli
    iexact Hkc
  ihave ⟨%w, #Hwc⟩ := watchClient_of_new cl addrs (tableWEnv Γ addrs tg (Classical.choice hV)) Γ $$ [Hnc Hnp Hms]
  · iframe #
  ihave ⟨%hcl, #Hlg⟩ := isNewClient_logger cl addrs _ $$ Hnc
  ihave #Hkw := kvWatcherW_of_dist wp_Watch cl w addrs tg (Classical.choice hV) Γ hpl.1 $$ [Pcli Ppb Pctx Hwc Htg]
  · iframe #
  ihave #Hwcli : epWatchCli cl w Γ.kv $$ []
  · iunfold watchClientAt at Hwc
    icases Hwc with ⟨-, -, #Hwf, -⟩
    iunfold epWatchCli
    iframe #
  (try wp_auto)
  ihave ⟨%dv1, defer, #Hdv1⟩ : iprop(∃ dv' : GoFunc, defer ↦ dv' ∗
      □ (∀ Ψ : val → IProp GF, ▷ Ψ #() -∗ WP (App (Val #dv') (Val #())) {{ Ψ }})) $$ [defer]
  · iexists _
    iframe defer
    iintro !> %Ψ HΨ
    wp_auto
    wp_apply wp_Close as %ce -
    · iframe #
    (try wp_auto)
    iapply Hdv
    iexact HΨ
  iclear Hdv
  wp_apply (wp_NewManager cl go!"nm/svc" hcl (by decide)) as %m #Hem
  (try wp_auto)
  wp_apply context.wp_Background
  wp_apply context.wp_WithCancel_Background iprop(True) $$ [$Pctx $Hcci]
    as %wctx %γc %cancel ⟨#Hcancel, #Hwctx, -, #Hwfrom⟩
  ihave #HoC := metadata.outgoingCtxOkC_bgFrom wctx $$ Hwfrom
  (try wp_auto)
  ihave ⟨%dv2, defer, #Hdv2⟩ : iprop(∃ dv' : GoFunc, defer ↦ dv' ∗
      □ (∀ Ψ : val → IProp GF, ▷ Ψ #() -∗ WP (App (Val #dv') (Val #())) {{ Ψ }})) $$ [defer]
  · iexists _
    iframe defer
    iintro !> %Ψ HΨ
    wp_auto
    wp_apply Hcancel $$ [] as -
    · itrivial
    (try wp_auto)
    iapply Hdv1
    iexact HΨ
  iclear Hdv1
  wp_apply (wp_NewWatchChannel m cl api w go!"nm/svc" Γ.kv false wctx _ _ nmTarget_size.1 nmTarget_size.2) $$ [Hlt]
    as %wch %werr ⟨Hlt, Hout⟩
  · iframe Hlt
    iframe #
    isplitl []
    · iapply ctxOk_of_isContext; iframe #
    isplitl []
    · iunfold ctxErrClientAllW at Hce
      iapply Hce $$ Hwctx
    · iapply EtcdGrove.context.watchCtx_of_isContext; iframe #
  icases Hout with (⟨%he, %γn, %σc, #Hpc, %Hwf, #Hch, Hrd⟩ | ⟨%he, -⟩)
  rotate_left
  · cases werr with
    | nil => exact absurd rfl he.1
    | ok e => ?_
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    wp_apply Hdv2
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst he
  (try wp_auto)
  -- the channel opened before any update
  imod (nmEnv_now N γr Γ.kv [σc] []) $$ Henv [Hpc] Hsent with ⟨Hsent, %σ1, %is1, %hn1⟩
  · iintro !>
    iapply BigSepL.bigSepL_singleton.2
    iexact Hpc
  have hz : nmUps nmDir σc = [] := hn1.1.start (hn1.2 σc (by simp))
  wp_apply (wp_NewBuilder cl)
  (try wp_auto)
  iStructNamed «$r0»
  irename : ("_" ∷ True : IProp GF) => Hjunk
  iclear Hjunk
  imod sync.init_Mutex (iprop(True)) ⊤ _ $$ mu [] with ⟨%γm, #Hmu⟩
  · itrivial
  ihave #Hcmu : nmConnMu «$r0_ptr» $$ []
  · iunfold nmConnMu; iexists γm; iexact Hmu
  ihave HR : nmConn «$r0_ptr» Γ.kv go!"nm/svc" 0 $$ [states]
  · iunfold nmConn
    iexists []
    isplitl
    · iunfold nmStates
      iexists slice.nil, []
      iframe states
      isplitl []
      · iapply ownSlice_nil
      isplitl []
      · iapply ownSliceCap_nil
      iintro !>
      iapply BigSepL2.bigSepL2_nil.2; itrivial
    · ipureintro; exact ⟨List.Pairwise.nil, fun r hr => by simp at hr⟩
  ihave #Hconn : connOk ⟨go.GoType.PointerType client.namingConn.ty, #«$r0_ptr»⟩ Γ.kv go!"nm/svc"
      (fun c => nmConn «$r0_ptr» Γ.kv go!"nm/svc" c) $$ []
  · iunfold connOk
    iintro !> %sl %adr %c %c' %ups %Φ' ⟨HR, %hc, Hsl, #Hs⟩ HΦ
    wp_apply (wp_UpdateState «$r0_ptr» sl adr c c' ups Γ.kv go!"nm/svc" hc.1 hc.2) $$ [HR Hsl] as HR
    · iframe HR Hsl; iframe #
    iapply HΦ; iexact HR
  wp_apply wp_Scheme
  (try wp_auto)
  have htgt : resTarget { URL' := { Scheme' := go!"etcd", Opaque' := [], User' := null, Host' := [], Path' := go!"/nm/svc", Fragment' := [], RawQuery' := [], RawPath' := [], RawFragment' := [], ForceQuery' := false, OmitHost' := false } } = go!"nm/svc" := by
    exact resTarget_nm _ rfl
  have hB := wp_Build cl api w { URL' := { Scheme' := go!"etcd", Opaque' := [], User' := null, Host' := [], Path' := go!"/nm/svc", Fragment' := [], RawQuery' := [], RawPath' := [], RawFragment' := [], ForceQuery' := false, OmitHost' := false } }
    ⟨go.GoType.PointerType client.namingConn.ty, #«$r0_ptr»⟩ (zero_val _) Γ.kv false
    (fun c => nmConn «$r0_ptr» Γ.kv go!"nm/svc" c) hcl
  rw [htgt] at hB
  have hB1 := hB (by decide) nmTarget_size.1 nmTarget_size.2
  wp_apply hB1 $$ [Hlt HR] as %res %rerr ⟨Hlt, Hout⟩
  · iframe Hlt HR
    iframe #
  clear hB hB1 htgt
  icases Hout with (⟨%he, %r, %hres, Hres⟩ | ⟨%he, -⟩)
  rotate_left
  · cases rerr with
    | nil => exact absurd rfl he.1
    | ok e => ?_
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    wp_apply Hdv2
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst he hres
  (try wp_auto)
  wp_apply Hready
  (try wp_auto)
  wp_apply (wp_namingWrites cl api m N γr Γ.kv hAs) $$ [Hlt Hsent] as %osl %lsl ⟨Hlt, %ops, %ok, Hops, Hls⟩
  · iframe Hlt Hsent; iframe #
  (try wp_auto)
  iunfold nmOps at Hops
  icases Hops with ⟨%vs, Hosl, -, #Hovs, Hsent⟩
  imod ownSlice_persist $$ Hosl with #Hosl
  ihave %Hol := ownSlice_len $$ Hosl
  ihave %Hvl := BigSepL2.bigSepL2_length $$ Hovs
  have hvl2 : vs.length = ops.length + 1 := by rw [Hvl]; simp
  have hoi : sint.Z (osl.len - W64 1) = (ops.length : Int) := by have := Hol.1; have := Hol.2; word
  have hoi' : sint.nat (osl.len - W64 1) = ops.length := by word
  obtain ⟨vl, hvl⟩ : ∃ vl, vs[ops.length]? = some vl := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hbd : 0 ≤ sint.Z (osl.len - W64 1) ∧ sint.Z (osl.len - W64 1) < sint.Z osl.len := by
    have := Hol.1; have := Hol.2; word
  simp only [hbd, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index osl (sint.Z (osl.len - W64 1)) vs DFrac.discard vl hbd.1 $$ [Hosl] as -
  · iframe #; ipureintro; rw [show (sint.Z (osl.len - W64 1)).toNat = ops.length from hoi']; exact hvl
  have hlast : (ops ++ [(NmId.last, ok)])[ops.length]? = some (NmId.last, ok) := by simp
  ihave ⟨#Hlu, %hlok⟩ := BigSepL2.bigSepL2_lookup hvl hlast $$ Hovs
  ihave #Hlu1 : upsAt vl.ups' [⟨W8 0, nmKey .last, go!"last", []⟩] $$ []
  · rw [show [(⟨W8 0, nmKey .last, go!"last", []⟩ : UpM)] = (NmId.last, ok).1.upMs from rfl]
    iexact Hlu
  iunfold upsAt at Hlu1
  icases Hlu1 with ⟨%lls, #Hlsl2, #Hlus⟩
  ihave %Hllen := BigSepL2.bigSepL2_length $$ Hlus
  obtain ⟨lp, rfl⟩ := List.length_eq_one_iff.1 (show lls.length = 1 from Hllen)
  ihave #Hlp := BigSepL2.bigSepL2_singleton.1 $$ Hlus
  ihave %Hlsn := ownSlice_len $$ Hlsl2
  have hlsn : sint.Z vl.ups'.len = 1 := by have := Hlsn.1; simp only [List.length_singleton] at this; word
  iunfold isUp at Hlp
  icases Hlp with ⟨%losl, #Hlpv, -⟩
  iStructNamed Hlpv
  ihave #Hlpu := Update
  iStructNamed Hlpu
  ihave #Hlpe := Endpoint
  iStructNamed Hlpe
  (try wp_auto)
  rw [hlok]
  cases ok
  · (try wp_auto)
    wp_apply (wp_rClose r _) $$ [Hres] as ⟨%c, -⟩
    · iframe Hres
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    wp_apply Hdv2
    (try wp_auto)
    iapply HΦ; iframe Hlt
  (try wp_auto)
  wp_apply (wp_AfterFunc _ cancel) $$ [] as %t Ht
  · wp_apply Hcancel $$ [] as -
    · itrivial
    ipureintro; exact isPanic_intoVal ()
  (try wp_auto)
  have hbd2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z vl.ups'.len := by rw [hlsn]; decide
  simp only [hbd2, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index vl.ups' (sint.Z (W64 0)) [lp] DFrac.discard lp (by decide) $$ [Hlsl2] as -
  · iframe #; ipureintro; rfl
  (try wp_auto)
  wp_apply (wp_namingCollect wch (nmKey .last) go!"nm/svc" Γ.kv γn σc Hwf.2) $$ [Hrd] as %gsl %gok Hcol
  · iframe Hrd; iframe #
  (try wp_auto)
  wp_apply (wp_Stop t) $$ [Ht] as %b -
  · iright; iexact Ht
  (try wp_auto)
  wp_apply (wp_rClose r _) $$ [Hres] as ⟨%c, HR⟩
  · iframe Hres
  (try wp_auto)
  cases gok
  · (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    wp_apply Hdv2
    (try wp_auto)
    iapply HΦ; iframe Hlt
  (try wp_auto)
  -- the service at the end: every state read is one of its past
  icases Hcol $$ %rfl with ⟨%g, %rest, %u, %cg, #Hgu, %huk, #Hgs⟩
  iunfold epSinceAt at Hgs
  icases Hgs with ⟨%σg, #Hpg, %hgot⟩
  iunfold nmConn at HR
  icases HR with ⟨%reps, HR, %hreps⟩
  iunfold nmStates at HR
  icases HR with ⟨%ssl, %svs, Hstates, Hssl, -, #Hsvs⟩
  imod ownSlice_persist $$ Hssl with #Hssl
  ihave #Hsin : □ [∗list] r ∈ reps, epSince Γ.kv go!"nm/svc" r.c r.ups $$ []
  · iintro !>
    iapply nmStates_since $$ Hsvs
  ihave ⟨%Lr, #HLr, %hLr⟩ := epSinces_out Γ.kv reps $$ Hsin
  ihave ⟨%ms, %σs, Hlsl, #Hσs, %hσs, Hms2⟩ := nmLists_split lsl Γ.kv $$ Hls
  imod (nmEnv_now N γr Γ.kv (σc :: σg :: (σs ++ Lr)) (ops ++ [(NmId.last, true)])) $$ Henv [] Hsent
    with ⟨-, %σ, %is, %hnow⟩
  · iintro !>
    iapply BigSepL.bigSepL_cons.2
    iframe Hpc
    iapply BigSepL.bigSepL_cons.2
    iframe Hpg
    iapply BigSepL.bigSepL_append.2
    iframe Hσs HLr
  obtain ⟨hnow, hall⟩ := hnow
  have hgx := hnow.got_start (hall σc (by simp)) (hall σg (by simp)) hz (c := cg) ⟨hgot.2.1, hgot.2.2.1, hgot.2.2.2⟩
  obtain ⟨q, hq, hgq⟩ : ∃ q, is[q]? = some .last ∧ g ++ [u] = ((is.take (q + 1)).map NmId.ups).flatten :=
    hnow.collected (by rw [← hgx]; exact List.prefix_append _ _) huk
  rw [hgq]
  wp_apply (wp_namingHistory gsl osl _ (is.take (q + 1)) (hnow.run.take (q + 1))) $$ [] as %hsl #Hhist
  · iframe Hgu
    iunfold opsAt
    iexists vs
    iframe Hosl Hovs
  (try wp_auto)
  ipersist hist
  ipersist last
  ihave %Hlsn2 := ownSlice_len $$ Hlsl
  ihave %Hmsl := BigSepL2.bigSepL2_length $$ Hms2
  -- the `List`s
  ihave HI : (∃ (j : w64) (m0 : Loc), "i" ∷ i_ptr ↦ j ∗ "l" ∷ l_ptr ↦ m0 ∗ "Hlsl" ∷ lsl ↦* ms ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j⌝ ∗ "Hms2" ∷ [∗list] m;σ ∈ ms;σs, m ↦$ epMap (epKvs go!"nm/svc" σ.kvs) : IProp GF)
    $$ [i l Hlsl Hms2]
  · iexists _, _
    simp only [named]
    iframe
    ipureintro; decide
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z lsl.len := ⟨Hj, by assumption⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem ms (sint.nat j) as mp
    obtain ⟨σl, hσl⟩ : ∃ σl, σs[sint.nat j]? = some σl :=
      ⟨_, List.getElem?_eq_getElem (by rw [← Hmsl]; exact (List.getElem?_eq_some_iff.1 Hmp_lookup).1)⟩
    wp_apply wp_load_slice_index lsl (sint.Z j) ms (DFrac.own 1) mp Hj $$ [Hlsl] as Hlsl
    · iframe; ipureintro; exact Hmp_lookup
    (try wp_auto)
    icases BigSepL2.bigSepL2_lookup_acc Hmp_lookup hσl $$ Hms2 with ⟨Hm, Hms2⟩
    have hσlm : σl ∈ σs := List.mem_of_getElem? hσl
    have hext : KVExt σl σ := hall σl (by simp [hσlm])
    have hmq : nmCut σ σl.rev ≤ q := hnow.before hq (hnow.last_out hext (hσs σl hσlm))
    wp_func_lits
    wp_bind (App (App (Val (map.forRange _ _)) _) _)
    iapply (wp_map_for_range (K := GoString) (V := endpoints.Endpoint) (fun keys (n : Int) =>
      iprop(⌜0 ≤ n⌝ ∗ ∃ (asl : GoSlice) (k0 : GoString) (e0 : endpoints.Endpoint), addrs_ptr ↦ asl ∗ k_ptr ↦ k0 ∗
        ep_ptr ↦ e0 ∗ ownSliceCap GoString asl (DFrac.own 1) ∗
        asl ↦* (keys.take n.toNat).map fun k => ((epMap (epKvs go!"nm/svc" σl.kvs) !! k).map (·.Addr')).getD []))) $$ Hm
    iintro %keys %Hkeys
    obtain ⟨hmem, hlen, hnd⟩ := Hkeys
    isplitl [addrs k ep]
    · isplitr
      · ipureintro; exact Int.le_refl _
      iexists slice.nil, _, _
      iframe addrs k ep
      isplitl []
      · iapply ownSliceCap_nil
      simp only [Int.toNat_zero, List.take_zero, List.map_nil]
      iapply ownSlice_nil
    isplitr
    · imodintro
      iintro %n %key %ev ⟨%Hki, %Hvv⟩ ⟨%hn, %asl, %k0, %e0, addrs, k, ep, Hcap, Hasl⟩
      obtain ⟨x, hx, hkx, hex⟩ := (hnow.list hext key ev).1 Hvv
      subst hex hkx
      (try wp_auto)
      have hkk : nmKey x = go!"nm/svc/" ++ x.str := rfl
      simp only [decide_eq_true hkk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      (try wp_auto)
      wp_apply wp_slice_literal (V := GoString)
      isplitr
      · ipureintro; rfl
      iintro %l1 ⟨Hl1, -⟩
      (try wp_auto)
      wp_apply wp_slice_append $$ [$Hasl $Hcap $Hl1] as %asl' ⟨Hasl, Hcap, -⟩
      (try wp_auto)
      unfold forMapPostcondition
      iright; ileft
      isplitr
      · ipureintro; rfl
      isplitr
      · ipureintro; omega
      iexists asl', _, _
      iframe addrs k ep Hcap
      have htk : keys.take (n + 1).toNat = keys.take n.toNat ++ [nmKey x] := by
        rw [show (n + 1).toNat = n.toNat + 1 by omega, List.take_add_one, Hki]; rfl
      rw [htk, List.map_append]
      simp only [List.map_cons, List.map_nil, Hvv, Option.map_some, Option.getD_some]
      iexact Hasl
    iintro ⟨-, %asl, %k0, %e0, addrs, k, ep, -, Hasl⟩ Hm
    ihave Hms2 := Hms2 $$ Hm
    imod ownSlice_persist $$ Hasl with #Hasl
    (try wp_auto)
    rw [show ((GMap.size (epMap (epKvs go!"nm/svc" σl.kvs)) : Nat) : Int).toNat = keys.length by rw [hlen]; rfl,
      List.take_length]
    have hmt := hnow.list_match hext hnd hmem rfl
    wp_apply (wp_namingFind hsl _ (W64 0) asl _ (by decide)) $$ [] as %rf %hrf
    · iframe Hhist Hasl
    have hrf0 : ¬ sint.Z rf < sint.Z (W64 0) := by
      rcases hrf with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd hmt (h _ _ (by simp) (hnow.hist hq hmq))
      · omega
    simp only [hrf0, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    wp_for_post
    iframe
    iexists _, _
    simp only [named]
    iframe
    ipureintro; word
  -- the resolver's states
  iStructNamedPrefix last "v"
  (try wp_auto)
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, -⟩
  (try wp_auto)
  ihave %Hssn := ownSlice_len $$ Hssl
  ihave %Hsrl := BigSepL2.bigSepL2_length $$ Hsvs
  irename «at» => Hat
  ihave HI : (∃ (j rr sn : w64) (a0 : GoSlice), "i" ∷ i_ptr ↦ j ∗ "Hat" ∷ at_ptr ↦ rr ∗ "seen" ∷ seen_ptr ↦ sn ∗
      "addrs" ∷ addrs_ptr ↦ a0 ∗ "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ 0 ≤ sint.Z rr ∧
        ∀ (k : Nat) (rep : NmRep), sint.nat j ≤ k → reps[k]? = some rep → sint.nat rr ≤ nmCut σ rep.c⌝ : IProp GF)
    $$ [i Hat seen addrs]
  · iexists _, _, _, _
    simp only [named]
    iframe
    ipureintro
    exact ⟨by decide, by decide, fun k rep _ _ => by rw [show sint.nat (W64 0) = 0 from rfl]; exact Nat.zero_le _⟩
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z ssl.len := ⟨Hj.1, by assumption⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem svs (sint.nat j) as asl
    obtain ⟨rep, hrep⟩ : ∃ rep, reps[sint.nat j]? = some rep :=
      ⟨_, List.getElem?_eq_getElem (by rw [← Hsrl]; exact (List.getElem?_eq_some_iff.1 Hasl_lookup).1)⟩
    wp_apply wp_load_slice_index ssl (sint.Z j) svs DFrac.discard asl Hj.1 $$ [Hssl] as -
    · iframe #; ipureintro; exact Hasl_lookup
    ihave ⟨#Hasl, -⟩ := BigSepL2.bigSepL2_lookup Hasl_lookup hrep $$ Hsvs
    (try wp_auto)
    simp only [hbd2, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index vl.ups' (sint.Z (W64 0)) [lp] DFrac.discard lp (by decide) $$ [Hlsl2] as -
    · iframe #; ipureintro; rfl
    (try wp_auto)
    wp_apply (wp_namingHas asl rep.addrs go!"last") $$ []
    · iframe #
    have hrm : rep ∈ reps := List.mem_of_getElem? hrep
    obtain ⟨σa, ha, σb, hb, hgr⟩ := hLr rep hrm
    have hmt := hnow.addrs (hall σa (by simp [ha])) (hall σb (by simp [hb])) hgr (hreps.2 rep hrm).2
    by_cases hla : go!"last" ∈ rep.addrs
    · simp only [hla, _root_.decide_true, ↓reduceIte]
      (try wp_auto)
      wp_for_post
      (try wp_auto)
      wp_apply wp_Itoa as %s1 -
      (try wp_auto)
      wp_apply wp_Itoa as %s2 -
      (try wp_auto)
      wp_apply wp_Itoa as %s3 -
      (try wp_auto)
      wp_apply wp_Itoa as %s4 -
      (try wp_auto)
      wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked]
      · itrivial
      (try wp_auto)
      wp_apply Hdv2
      (try wp_auto)
      iapply HΦ; iframe Hlt
    simp only [hla, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    have hmq : nmCut σ rep.c ≤ q := hnow.before hq fun h => hla (hmt.2 _ ((hnow.last_live _).2 h))
    wp_apply (wp_namingFind hsl _ rr asl rep.addrs Hj.2.1) $$ [] as %rf %hrf
    · iframe #
    have hle := Hj.2.2 _ rep (Nat.le_refl _) hrep
    have hrf1 : sint.Z rr ≤ sint.Z rf ∧ sint.nat rf ≤ nmCut σ rep.c := by
      rcases hrf with ⟨-, h⟩ | ⟨h, -, h2⟩
      · exact absurd hmt (h _ _ hle (hnow.hist hq hmq))
      · refine ⟨h, ?_⟩
        by_cases hc : sint.nat rf ≤ nmCut σ rep.c
        · exact hc
        · exact absurd hmt (h2 _ _ hle (by omega) (hnow.hist hq hmq))
    have hrf0 : ¬ sint.Z rf < sint.Z (W64 0) := by have := Hj.2.1; have := hrf1.1; word
    (try wp_auto)
    simp only [hrf0, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    wp_for_post
    iframe
    iexists _, _, _, _
    simp only [named]
    iframe
    ipureintro
    refine ⟨by word, by have := Hj.2.1; have := hrf1.1; omega, fun k rep' hk hk' => ?_⟩
    have hjk : sint.nat j < k := by
      have : sint.nat (j + W64 1) = sint.nat j + 1 := by word
      omega
    have hcc : rep.c ≤ rep'.c := by
      obtain ⟨h1, h1'⟩ := List.getElem?_eq_some_iff.1 hrep
      obtain ⟨h2, h2'⟩ := List.getElem?_eq_some_iff.1 hk'
      rw [← h1', ← h2']
      exact List.pairwise_iff_getElem.1 hreps.1 _ _ h1 h2 hjk
    exact Nat.le_trans hrf1.2 (nmCut_mono σ hcc)
  (try wp_auto)
  wp_apply wp_Itoa as %s1 -
  (try wp_auto)
  wp_apply wp_Itoa as %s2 -
  (try wp_auto)
  wp_apply wp_Itoa as %s3 -
  (try wp_auto)
  wp_apply wp_Itoa as %s4 -
  (try wp_auto)
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked]
  · itrivial
  (try wp_auto)
  wp_apply Hdv2
  (try wp_auto)
  iapply HΦ; iframe Hlt

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
