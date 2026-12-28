/- The two reads and Dequeue use the same client's history. A retry may add
   entries, so the checker uses the observed pair and a surviving version. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck.FifoLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QueueNetworkLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.BarrierGenerationLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KVCallsDist
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.PrefixClearLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipecheck
open Iris Iris.BI Iris.ProofMode Net client concurrency recipes etcd_dist etcd_dist_client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck

private theorem pair_of_length_two {α : Type} {l : List α} (h : l.length = 2) :
    ∃ x y, l = [x, y] := by
  match l with
  | [x,y] => exact ⟨x,y,rfl⟩
  | [] | [_] | _ :: _ :: _ :: _ => simp at h

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

private theorem wp_queue_read [EM : EtcdModel GF] (kv ctx : GoInterfaceOk)
    (cs : context.ContextDesc (IProp GF)) (sl : GoSlice) (r : w64) :
  {{ levelTok 0 ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗
     isQueueKV kv go!"recipes/q" ∗ optsAt sl [withPrefixM] ∗ etcdReached r }}
    (App (App (App (Val #(methods kv.ty go!"Get" kv.v))
      (Val #(GoInterface.ok ctx))) (Val #go!"recipes/q")) (Val #sl))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
     (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ prefixRead go!"recipes/q" r resp) }} := by
  let key := go!"recipes/q"
  iintro %Φ ⟨Hlt, #Hctx, #Hmd, #Hkv, #Hopts, #Hr⟩ HΦ
  iunfold isQueueKV at Hkv
  ihave #HG := Hkv $$ %ctx %cs %key %sl %([withPrefixM]) %r
  iapply HG $$ [Hlt] [HΦ]
  · iframe Hlt Hctx Hmd Hopts Hr
    ipureintro
    have hp : key ≠ [] := by decide
    refine ⟨?_, opGetModel_withPrefix_t key, ?_, opGetModel_withPrefix_serializable key,
      cacheGet_size (by decide)⟩
    · rintro ⟨-, h⟩; simp [op_simps] at h
    · simp [OpFull.getExact, op_simps, hp]
  inext
  iintro %resp %err ⟨Hlt, Hres⟩
  iapply HΦ
  iframe Hlt
  iunfold kvGetResultR at Hres
  icases Hres with (%Hne | ⟨%He, %R, #Hrev, #HR, %Hle, Hkvs⟩)
  · ileft; ipureintro; exact Hne
  iright
  isplitr
  · ipureintro; exact He
  rw [ite_eq_left (opGetModel_withPrefix_isPrefixGet key)]
  icases Hkvs with ⟨%m, #Hm, #Hresp⟩
  ihave ⟨%s, #Hs, %Hlen, #Hvals⟩ := isEtcdKvs_elim R key m $$ Hm
  iunfold getRespKvs at Hresp
  icases Hresp with ⟨%out, #Hsl, #Hps⟩
  ihave %Hn := ownSlice_len $$ Hps
  unfold prefixRead
  iexists R, s, out, m
  iframe Hrev HR Hs Hsl Hps Hvals
  ipureintro
  rw [List.length_map, Hlen.1] at Hn
  exact ⟨Hle.1 (opGetModel_withPrefix_serializable key), by word⟩

variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.cache.v3.Assumptions]

theorem checkQueue.wp_proof [π : NetProtoGS]
    (cl : Loc) (eps : List GoString) (t : GName) (V : WEnv GF)
    (Γ : DistView) (hauth : Γ.auth = false) (γ : KMNames) (hγ : γ.kv = Γ.kv)
    (hW : γ.W = recipeLog) (hne : eps ≠ []) (ctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck ∗
      levelTok 0 ∗ isNewClient cl eps (tableWEnv Γ eps t V) ∗ clientNoProxy cl ∗
      membersAt (Gg := hG.goose_globalGS) eps Γ ∗ auth.modeTag t auth.AuthMode.off ∗
      kmInv γ ∗ kmReachedAt γ (W64 1) ∗ context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx }}
    (App (App (Val (@! checkQueue)) (Val #(GoInterface.ok ctx))) (Val #cl))
  {{ (ok : Bool), RET #ok; levelTok 0 }} := by
  letI : EtcdModel GF := etcdModelOfKV γ
  wp_start as ⟨Hlt, #Hcl, #Hnp, #Hms, #Ht, #Hinv, #H1, #Hctx, #Hmd⟩
  ihave #Pr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes $$ []
  · iPkgInit
  ihave #Hlo : etcdReached (GF := GF) (W64 1) $$ []
  · unfold etcdReached
    iright
    iexists W64 1
    isplitr
    · ipureintro; exact Int.le_refl _
    imodintro
    rw [etcdModelOfKV_etcdReachedAt]
    iexact H1
  ihave ⟨%kv, #Hkv, #Hq⟩ := barrierPointClient_of_new cl eps (tableWEnv Γ eps t V)
    Γ hauth γ hγ go!"recipes/q" (by decide) $$ [$Pr $Hcl $Hnp $Hms $Hinv]
  wp_auto
  wp_apply wp_NewQueue_network cl eps t V Γ hauth γ hγ hW go!"recipes/q" (by decide) hne
    $$ [$Pr $Hcl $Hnp $Hms $Ht $Hinv $H1] as %q #HQ
  · ipureintro; decide
  wp_apply Queue.wp_EnqueueNetworkZero q cl go!"recipes/q" go!"first"
    $$ [$Pr $Hlt $HQ] as %err ⟨Hlt, -⟩
  · ipureintro; decide
  cases err
  · wp_auto
    iapply HΦ; iexact Hlt
  wp_auto
  wp_apply Queue.wp_EnqueueNetworkZero q cl go!"recipes/q" go!"second"
    $$ [$Pr $Hlt $HQ] as %err ⟨Hlt, -⟩
  · ipureintro; decide
  cases err
  · wp_auto
    iapply HΦ; iexact Hlt
  wp_auto
  wp_apply (EtcdGrove.WithPrefix.wp_proof EtcdGrove.getPrefix.wp_proof) as %af #Haf
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %al ⟨Hal, -⟩
  ipersist Hal
  ihave #Haopts := optsAt_single (GF := GF) _ af withPrefixM $$ [Hal Haf]
  · iframe #
  try wp_auto
  wp_apply wp_queue_read kv ctx cs _ (W64 1) $$ [$Hlt $Hctx $Hmd $Hq $Haopts $Hlo]
    as %aresp %err ⟨Hlt, Hares⟩
  icases Hares with (%Hne | ⟨%He, Hapre⟩)
  · cases err with
    | nil => exact absurd rfl Hne
    | ok _ => wp_auto; iapply HΦ; iexact Hlt
  subst err
  iunfold prefixRead at Hapre
  icases Hapre with ⟨%aR, %ast, %asl, %am, #Harev, #HaR, #Has, #Hasl, #Haps, #Havs, %Hale⟩
  wp_auto

  by_cases ha : asl.len = W64 2
  rotate_left
  · rw [decide_eq_false ha]
    wp_auto
    iapply HΦ; iexact Hlt
  rw [decide_eq_true ha]
  wp_auto
  wp_apply Queue.wp_DequeueNetwork q cl go!"recipes/q" aR $$ [$Pr $Hlt $HQ $HaR]
    as %got %err ⟨Hlt, Hdeq⟩
  · ipureintro; word
  icases Hdeq with (⟨%He, %it, %d, #Hd, Hclaim, Hsel, %Hgot⟩ | %Hne)
  rotate_left
  · cases err with
    | nil => exact absurd rfl Hne
    | ok _ => wp_auto; iapply HΦ; iexact Hlt
  subst err
  wp_auto
  wp_apply (EtcdGrove.WithPrefix.wp_proof EtcdGrove.getPrefix.wp_proof) as %bf #Hbf
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %bl ⟨Hbl, -⟩
  ipersist Hbl
  ihave #Hbopts := optsAt_single (GF := GF) _ bf withPrefixM $$ [Hbl Hbf]
  · iframe #
  try wp_auto
  wp_apply wp_queue_read kv ctx cs _ d $$ [$Hlt $Hctx $Hmd $Hq $Hbopts $Hd]
    as %bresp %err ⟨Hlt, Hbres⟩
  icases Hbres with (%Hne | ⟨%He, Hbpre⟩)
  · cases err with
    | nil => exact absurd rfl Hne
    | ok _ => wp_auto; iapply HΦ; iexact Hlt
  subst err
  iunfold prefixRead at Hbpre
  icases Hbpre with ⟨%bR, %bs, %bsl, %bm, #Hbrev, #HbR, #Hbs, #Hbsl, #Hbps, #Hbvs, %Hble⟩
  wp_auto

  by_cases hb : bsl.len = W64 1
  rotate_left
  · rw [decide_eq_false hb]
    wp_auto
    iapply HΦ; iexact Hlt
  rw [decide_eq_true hb]
  wp_auto
  ihave %Hna := ownSlice_len $$ Haps
  ihave %Hnb := ownSlice_len $$ Hbps
  rw [List.length_map] at Hna Hnb
  obtain ⟨x,y,rfl⟩ := pair_of_length_two (show ast.length = 2 by word)
  obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp (show bs.length = 1 by word)
  obtain ⟨px,py,rfl⟩ := pair_of_length_two (show am.length = 2 by word)
  obtain ⟨pw,rfl⟩ := List.length_eq_one_iff.mp (show bm.length = 1 by word)
  ihave #Hx := kvValsAt_at [px,py] [x,y] 0 px x rfl rfl $$ Havs
  ihave #Hy := kvValsAt_at [px,py] [x,y] 1 py y rfl rfl $$ Havs
  ihave #Hw := kvValsAt_at [pw] [w] 0 pw w rfl rfl $$ Hbvs
  ihave #Hmod := Hw
  iunfold kvValAt at Hmod
  icases Hmod with ⟨%_, %_, -, -, -, #Hmr, -⟩
  iunfold getRespRev at Harev
  icases Harev with ⟨%hdr, #Hhdr, -, #Hrev⟩
  simp only [List.map_cons, List.map_nil]
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z bsl.len from by rw [hb]; decide)]
  wp_apply wp_load_slice_index bsl (sint.Z (W64 0)) [pw.2] DFrac.discard pw.2 (by decide) $$ [Hbps] as -
  · iframe Hbps; ipureintro; rfl
  try wp_auto
  by_cases hm : sint.Z aR < sint.Z w.modRev
  · rw [decide_eq_true hm]
    wp_auto
    iapply HΦ; iexact Hlt
  rw [decide_eq_false hm]
  ihave %Hclaim := queueSurvivor_two γ go!"recipes/q" aR d bR x y it w
    (Int.le_of_not_gt hm) Hble.1 $$ [$Has $Hbs $Hsel $Hclaim]
  wp_auto
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z asl.len from by rw [ha]; decide)]
  wp_apply wp_load_slice_index asl (sint.Z (W64 0)) [px.2,py.2] DFrac.discard px.2 (by decide) $$ [Haps] as -
  · iframe Haps; ipureintro; rfl
  try wp_auto
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) < sint.Z asl.len from by rw [ha]; decide)]
  wp_apply wp_load_slice_index asl (sint.Z (W64 1)) [px.2,py.2] DFrac.discard py.2 (by decide) $$ [Haps] as -
  · iframe Haps; ipureintro; rfl
  try wp_auto
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z bsl.len from by rw [hb]; decide)]
  wp_apply wp_load_slice_index bsl (sint.Z (W64 0)) [pw.2] DFrac.discard pw.2 (by decide) $$ [Hbps] as -
  · iframe Hbps; ipureintro; rfl
  try wp_auto
  wp_apply checkFIFO.wp_proof got px.2 py.2 pw.2 x y it w Hgot.1 Hclaim
    $$ [$Hpkg $Hlt $Hx $Hy $Hw] as Hlt
  try wp_auto
  iapply HΦ; iexact Hlt

end Perennial.EtcdGrove.recipecheck
