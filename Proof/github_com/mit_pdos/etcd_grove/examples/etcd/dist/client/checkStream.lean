/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/checkStream.lean` (#101 item 7). Lean-first
(no Rocq counterpart).

`checkStream(cli, rev)`: the client's `KV` (`kvClient_of_new`), its context (`WithTimeout(Background(), ...)`,
`wp_WithTimeout_bg`) and its deferred cancel; the `GetStream` of compact's prefix at `rev` with a random limit over
the view's `RangeStream` entry (`wp_cliGetStream`), merged (`GetStreamToGetResponse`): with a header, the merge is
the whole range at a read `sv` of a prefix `A0` of the cluster's log (`stream_merged`), which the shared history
follows (`kvPfx_seenLog`); the `Get` of the same range after it (`wp_cliGetRC_at`, compact's read update from that
bound, `cwReadAuL`) reads a later state, which at `rev` is `sv`'s (`stateAt_later`), so both answer the same
`Count`, `More` and key-values (`stream_get_agree`) and the comparisons do not panic.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.checkStream
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CompactCallsDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.GetStreamDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.StreamChunks
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.StreamSeen
public import Spec.go_etcd_io.etcd.client.v3.GetStreamToGetResponse
public import Proof.go_etcd_io.etcd.client.v3.RangeRespMerge
public import Spec.go_etcd_io.etcd.client.v3.WithRev
public import Spec.go_etcd_io.etcd.client.v3.WithPrefix
public import Spec.go_etcd_io.etcd.client.v3.WithLimit
public import Perennial.Spec.github_com.goose_lang.primitive.RandomUint64
public import Perennial.Spec.context.Background
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Proof.google_golang_org.grpc.mem.SliceLoop
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

attribute [-instance] pure_wp_slice_for_range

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

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem checkStream.wp_proof
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_RandomUint64 : github_com.goose_lang.primitive.RandomUint64.spec (GF := GF) (hG := hG))
    (wp_WithLimit : WithLimit.spec (GF := GF) (hG := hG))
    (wp_WithPrefix : WithPrefix.spec (GF := GF) (hG := hG))
    (wp_WithRev : WithRev.spec (GF := GF) (hG := hG))
    (wp_GetStream : kv.GetStream.spec (GF := GF) (hG := hG))
    (wp_GetStreamToGetResponse : GetStreamToGetResponse.spec (GF := GF) (hG := hG))
    (wp_KV_Get : kv.Get.spec (GF := GF) (hG := hG)) :
    checkStream.spec (GF := GF) (hG := hG) := by
  intro π cl rev eps tg V0 Γ γr γ γF γh σ₀ hr hauth hAs
  wp_start as ⟨Hlt, #Hnc, #Htg, %Hne, #Hnp, #Hms, #Hkvi, #Hpfx, #Hcw⟩
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave ⟨%api, #Hkc⟩ := kvClient_of_new cl eps (tableWEnv Γ eps tg V0) Γ $$ [Hnc Hnp Hms]
  · iframe #
  ihave #HcliKV := kvClientAt_kv cl api eps (tableWEnv Γ eps tg V0) Γ $$ Hkc
  ihave #Hcall := kvCallsAt_of_kvClientAt cl api eps (tableWEnv Γ eps tg V0) Γ hauth $$ Hkc
  ihave #Hdesc := kvRangeStreamDescOk_of_init (hG := hG) $$ Ppb
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  ihave ⟨%dv, defer, #Hdv⟩ : iprop(∃ dv : GoFunc, defer ↦ dv ∗
      □ (∀ Ψ : val → IProp GF, ▷ Ψ #() -∗ WP (App (Val #dv) (Val #())) {{ Ψ }})) $$ [defer]
  · iexists _
    iframe defer
    iintro !> %Ψ HΨ
    wp_auto
    (try iexact HΨ)
  -- `ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)`, `defer cancel()`
  wp_apply wp_Background
  (try wp_auto)
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %ctx %cd %cancel ⟨#Hcancel, #Hctx, #Hce, -⟩
  (try wp_auto)
  ihave ⟨%dv', defer, #Hdv'⟩ : iprop(∃ dv' : GoFunc, defer ↦ dv' ∗
      □ (∀ Ψ : val → IProp GF, ▷ Ψ #() -∗ WP (App (Val #dv') (Val #())) {{ Ψ }})) $$ [defer]
  · iexists _
    iframe defer
    iintro !> %Ψ HΨ
    wp_auto
    (try (wp_apply Hcancel $$ []; (try itrivial); (try wp_auto)))
    iapply Hdv
    iexact HΨ
  iclear Hdv
  -- `lim := clientv3.WithLimit(int64(primitive.RandomUint64() % (compactRounds + 2)))`
  wp_apply wp_RandomUint64 as %r -
  (try wp_auto)
  wp_apply wp_WithLimit as %fl #Hfl
  (try wp_auto)
  generalize hn : r % W64 22 = n
  -- `ch, err := cli.GetStream(ctx, compactPrefix, clientv3.WithPrefix(), clientv3.WithRev(rev), lim)`
  wp_apply wp_WithPrefix as %fp #Hfp
  wp_apply (wp_WithRev rev) as %fr #Hfr
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨Hosl, -⟩
  ipersist Hosl
  (try wp_auto)
  generalize hosl : slice.mk osl _ _ = optsSl
  ihave #Hopts : optsAt optsSl (csOpts rev n) $$ []
  · iunfold optsAt
    iexists _
    iframe Hosl
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %f %g %Hf %Hg
    rcases i with _ | _ | _ | i
    · cases Hf; cases Hg; iexact Hfp
    · cases Hf; cases Hg; iexact Hfr
    · cases Hf; cases Hg; iexact Hfl
    · simp at Hf
  ihave #Hopts' := optsAt_res optsSl (csOpts rev n) iprop(True) $$ Hopts
  have hpan : ¬ opGetPanics (csOpts rev n) ∧ (opGetModel compactPfx (csOpts rev n)).t = W64 1 :=
    ⟨by simp [opGetPanics, opFold, withPrefixM, withRevM, withLimitM, OpFull.newOp, OpModel.zero], rfl⟩
  have hsz : opSizeOk (opGetModel compactPfx (csOpts rev n)) :=
    opSizeOk_opGetModel (K := 70) (E := 70) (V := 0)
      (optsKeep_cons (withPrefixM_keep (by decide) (by decide))
        (optsKeep_cons (withRevM_keep rev) (optsKeep_cons (withLimitM_keep n) (optsKeep_nil _ _ _))))
      (by decide) (by decide)
  wp_apply (wp_cliGetStream wp_GetStream cl api eps (tableWEnv Γ eps tg V0) Γ ctx cd compactPfx optsSl
      (csOpts rev n) iprop(True) hauth hpan hsz) $$ [Hlt] as %ch %err ⟨Hlt, -, Hout⟩
  · iframe Hlt
    iframe #
  icases Hout with (⟨%Herr, %γc, %γs, #Hsp, Hcons, Hup⟩ | %Herr)
  rotate_left
  · -- an error: `return false`
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    wp_auto
    wp_apply Hdv'
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Herr
  ihave #Hup' : monoListIdxOwn (GF := GF) γs.up 0 (rangeWireOf (opGetModel compactPfx (csOpts rev n))) $$ [Hup]
  · iapply (show upAt (GF := GF) (Req := v3rpc.pbRangeRequestS) γs 0
        (rangeWireOf (opGetModel compactPfx (csOpts rev n))) ⊢
        monoListIdxOwn (GF := GF) γs.up 0 (rangeWireOf (opGetModel compactPfx (csOpts rev n))) from .rfl)
    iexact Hup
  (try wp_auto)
  -- `s, err := clientv3.GetStreamToGetResponse(ch)`
  wp_apply (wp_GetStreamToGetResponse γc ch (getStreamF (etcdRangeStreamDnUV (Gg := hG.goose_globalGS) Γ.kv) γs)
      (fun _ => iprop(True))) $$ [Hcons] as %s %serr Hg
  · iframe #
    iframe Hcons
  icases Hg with (⟨%Hserr, %vs, %cs, -, %Hvl, Hcs, Hs⟩ | ⟨%Hsn, %vs, %v, -, %Hserr⟩)
  rotate_left
  · -- an error: `return false`
    obtain ⟨-, Hne'⟩ := Hserr
    cases serr with
    | nil => exact absurd rfl Hne'
    | ok ei => ?_
    wp_auto
    wp_apply Hdv'
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Hserr
  (try wp_auto)
  -- `if err != nil || s.Header == nil { return false }`
  rcases hh : (cs.foldl EtcdPb.rangeRespMergeC EtcdPb.rangeRespEmpty).header with _ | hd
  · iunfold EtcdPb.rangeRespDecSt at Hs
    icases Hs with ⟨%v, Hl, Hh, %Hd, -, -, -⟩
    rw [hh]
    iunfold EtcdPb.optHdrDec at Hh
    icases Hh with %Hhn
    wp_auto
    rw [Hhn]
    wp_auto
    wp_apply Hdv'
    (try wp_auto)
    iapply HΦ; iframe Hlt
  have hne : (cs.foldl EtcdPb.rangeRespMergeC EtcdPb.rangeRespEmpty).header ≠ none := by rw [hh]; simp
  obtain ⟨hx, hco, hrv⟩ := csOp_facts compactPfx (by decide) rev n
  imod (stream_merged_at Γ.kv γs _ rev hx hco hrv hr cs hne) $$ Hup' Hcs with ⟨%A0, %sv, #HA0, %Hsv⟩
  obtain ⟨hlog, hch, hsrv, hlt, hkvs, hcnt, hmo, huf⟩ := Hsv
  imod (rangeRespDecSt_recv s _ huf (by rw [hh]; rfl) ⊤) $$ Hs with ⟨#Hrecv, %ssl, %sps, #Hskf, Hssl, #Hskv⟩
  iunfold rangeRespRecv at Hrecv
  icases Hrecv with ⟨%Hsnn, %sh, #HsH, #HshF, #HsM, #HsC⟩
  iunfold hdrFull at HshF
  icases HshF with ⟨%Hshn, -⟩
  wp_auto
  simp only [decide_eq_false Hshn]
  wp_auto
  -- the stream's read is a prefix of the cluster's log, which the shared history follows
  imod (kvPfx_seenLog Γ.kv compactPfx γ cwOk γh σ₀ γr A0) $$ Hpfx Hkvi HA0 with ⟨%l, #Hl, %Hseen⟩
  obtain ⟨σn, M, lt, hln, hen, hσn, hAM⟩ := Hseen
  ihave #Hau := cwReadAuL (Gg := hG.goose_globalGS) Γ.kv γ γF γh σ₀ l $$ [Hpfx Hcw Hl]
  · iframe #
  -- `g, err := cli.Get(ctx, compactPrefix, clientv3.WithPrefix(), clientv3.WithRev(rev), lim)`
  wp_apply wp_WithPrefix as %gp #Hgp
  wp_apply (wp_WithRev rev) as %gr #Hgr
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %gsl ⟨Hgsl, -⟩
  ipersist Hgsl
  (try wp_auto)
  generalize hgsl : slice.mk gsl _ _ = optsG
  ihave #HoptsG : optsAt optsG (csOpts rev n) $$ []
  · iunfold optsAt
    iexists _
    iframe Hgsl
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %f %g %Hf %Hg
    rcases i with _ | _ | _ | i
    · cases Hf; cases Hg; iexact Hgp
    · cases Hf; cases Hg; iexact Hgr
    · cases Hf; cases Hg; iexact Hfl
    · simp at Hf
  ihave #HoptsG' := optsAt_res optsG (csOpts rev n) iprop(True) $$ HoptsG
  wp_apply (wp_cliGetRC_at wp_KV_Get cl api Γ ctx cd compactPfx optsG (csOpts rev n) iprop(True)
      (fun σ => iprop(⌜l <+: σ.changes ∧ KVExt σ₀ σ⌝)) hpan (by rfl) hsz) $$ [Hlt] as %g %gerr ⟨Hlt, -, Hgo⟩
  · iframe Hlt
    iframe #
    try isplitl []
    try itrivial
    rw [show (opGetModel compactPfx (csOpts rev n)).base.sortSet = false from rfl]
    iapply sortNamesIf_false
  icases Hgo with (⟨%Hgerr, %mg, %σg, #Hmg, #HQg, %Hsg⟩ | %Hgfail)
  rotate_left
  · -- an error: `return false`
    obtain ⟨Hgerr, -⟩ := Hgfail
    cases gerr with
    | nil => exact absurd rfl Hgerr
    | ok ei => ?_
    wp_auto
    wp_apply Hdv'
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Hgerr
  icases HQg with %Hσg
  -- the get's state at `rev` is the stream's read's (`stateAt_later`), so they agree (`stream_get_agree`)
  have hrr : σg.readRev rev = sint.nat rev := by
    unfold KVState.readRev; rw [ite_eq_right (by omega)]
  have e1 : (withRevM rev (withPrefixM (OpFull.getInit compactPfx))).base.rev = rev := rfl
  have hat := stateAt_later σ₀ σn σg sv.log M lt hσn (by rw [hlog]; exact hAM) hen Hσg.2
    (by rw [hln]; exact Hσg.1) (sint.nat rev) hlt
  obtain ⟨hgs, hgc, -, -⟩ := Hsg
  simp only [e1, hrr] at hgs hgc
  obtain ⟨-, hk, hm, hc⟩ := stream_get_agree _ sv _ hx hco (by rw [hrv]; exact hr) hsrv hch
    (by rw [hrv, ← hat]) mg.kvs mg.more hgs
  have hCk : (cs.foldl EtcdPb.rangeRespMergeC EtcdPb.rangeRespEmpty).kvs.map kvOfC = mg.kvs := by
    rw [hkvs, hk]
  have hCc : (cs.foldl EtcdPb.rangeRespMergeC EtcdPb.rangeRespEmpty).count = mg.count := by
    rw [hcnt, hc, hgc]
  have hCm : (cs.foldl EtcdPb.rangeRespMergeC EtcdPb.rangeRespEmpty).more = mg.more := by
    rw [hmo, hm]
  iunfold rangeRespMsg at Hmg
  icases Hmg with ⟨%Hgnn, %gh, %gsl', %gps, #HgH, -, #HgK, #Hgsl, #Hgkv, #HgM, #HgC⟩
  iunfold txn.kvsIs at Hskv Hgkv
  icases Hskv with ⟨%Hsl1, #Hsall⟩
  icases Hgkv with ⟨%Hgl1, #Hgall⟩
  ihave %Hsln := ownSlice_len _ _ _ $$ Hssl
  ihave %Hgln := ownSlice_len _ _ _ $$ Hgsl
  (try wp_auto)
  simp only [hCc, decide_true, Bool.not_true]
  (try wp_auto)
  simp only [hCm, decide_true, Bool.not_true]
  (try wp_auto)
  have hpl : sps.length = gps.length := by
    rw [Hsl1, Hgl1, ← hCk]; simp [rangeRespToM]
  have hll : ssl.len = gsl'.len := by
    have h1 := Hsln.1; have h2 := Hgln.1; have h3 := Hsln.2; have h4 := Hgln.2
    rw [hpl] at h1
    word
  simp only [hll, decide_true, Bool.not_true]
  (try wp_auto)
  -- `for i, kv := range s.Kvs`: the `i`th key-value is the get's `i`th
  have hkv : ∀ (j : Nat) (v : EtcdKv), (rangeRespToM (cs.foldl EtcdPb.rangeRespMergeC EtcdPb.rangeRespEmpty)).kvs[j]? = some v →
      mg.kvs[j]? = some v := by
    intro j v h; rw [← hCk]; simpa [rangeRespToM] using h
  wp_apply (grpc.mem.wp_slice_range_ro (V := Loc) _ ssl sps (DFrac.own 1) _
      (fun _ => iprop(∃ (a : Loc) (b : w64), kv_ptr ↦ a ∗ i_ptr ↦ b ∗ g_ptr ↦ g))) $$ Hssl [kv i g]
  · iexists _, _; iframe
  · imodintro
    iintro %j %x %hx ⟨%a, %b, kv, i, g⟩ Hssl
    have hj : j < sps.length := (List.getElem?_eq_some_iff.1 hx).1
    obtain ⟨v, hv⟩ : ∃ v, (rangeRespToM (cs.foldl EtcdPb.rangeRespMergeC EtcdPb.rangeRespEmpty)).kvs[j]? = some v :=
      ⟨_, List.getElem?_eq_getElem (by rw [← Hsl1]; exact hj)⟩
    obtain ⟨y, hy⟩ : ∃ y, gps[j]? = some y := ⟨_, List.getElem?_eq_getElem (by rw [← hpl]; exact hj)⟩
    ihave #Hx := Hsall $$ %j %x %v %hx %hv
    ihave #Hy := Hgall $$ %j %y %v %hy %(hkv j v hv)
    iunfold txn.kvIs at Hx Hy
    icases Hx with ⟨%xk, %xv, #HxK, #HxKs, #HxC, #HxM, #HxV, #HxVf, #HxVs, #HxL, %Hxn⟩
    icases Hy with ⟨%yk, %yv, #HyK, #HyKs, #HyC, #HyM, #HyV, #HyVf, #HyVs, #HyL, %Hyn⟩
    wp_auto
    have hb : 0 ≤ sint.Z (W64 (j : Int)) ∧ sint.Z (W64 (j : Int)) < sint.Z gsl'.len := by
      have := Hgln.1; constructor <;> word
    simp only [hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index _ (sint.Z (W64 (j : Int))) _ DFrac.discard y hb.1 $$ [Hgsl] as -
    · iframe Hgsl; ipureintro; rw [show (sint.Z (W64 (j : Int))).toNat = j by word]; exact hy
    (try wp_auto)
    wp_apply wp_bytes_to_string xk v.key DFrac.discard $$ [HxKs] as -
    · iframe #
    (try wp_auto)
    wp_apply wp_bytes_to_string yk v.key DFrac.discard $$ [HyKs] as -
    · iframe #
    (try wp_auto)
    (try simp only [decide_true, Bool.not_true])
    (try wp_auto)
    wp_apply wp_bytes_to_string xv v.value DFrac.discard $$ [HxVs] as -
    · iframe #
    (try wp_auto)
    wp_apply wp_bytes_to_string yv v.value DFrac.discard $$ [HyVs] as -
    · iframe #
    (try wp_auto)
    (try simp only [decide_true, Bool.not_true])
    (try wp_auto)
    isplitl []
    · itrivial
    isplitl [kv i g]
    · iexists _, _; iframe
    iexact Hssl
  · iintro - Hssl
    wp_auto
    wp_apply Hdv'
    (try wp_auto)
    iapply HΦ; iframe Hlt

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
