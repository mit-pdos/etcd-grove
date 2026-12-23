/-
Proof of `Spec/.../dist/client/RunCache.lean` (#50 F6, #84 cachelin, `notes/etcd-dist-plan.md` §29). Lean-first
(no Rocq counterpart).

The cache example's `Main` (`Proof/.../cache/Main.lean`) after its start, over the share `cacheShare` (kv-style, the
cache workload's pending-writes invariant `pendCtxH`, `PendH.lean`): `newClient` (its failure ends the workload,
`ended`); the client is the cache's at the adapter's model `etcdModelOfKV γkm` (`isEtcdClient_of_dist`, its reads from
the pending-writes invariant, `kmReadSrc_of_pendH`); `cache.New` at txnwork's prefix (`cachePfx`) and the default
configuration (its error ends the workload) and `defer c.Close()`; `WithCancel(Background())` and its `defer cancel()`;
the cache's watch of the prefix from revision `2` (`Cache.Watch`, with the machine's whole thread token); the readers'
pool of `New`'s store readers with the thread's level-`1` token deposited (`rd_alloc`, `CacheRdPool.lean`); `ready()`;
`cacheHistory` (the writers' Puts through their machines and the readers' cache gets, perclient's `History`); the slot
count (`opsSlots`, `slotsUsed_nodup`, `slotsUsed_mem`, `slots_perm`): the history's calls used every slot, so the pool
closes (`rd_close`: the level-`1` token and a reader back) and every attempted input is a call's (`attempted_ops`);
`checkCacheLin` (porcupine's verdict `Ok`); `cachePuts` (`tried`, and `oks` with each successful Put's `okFactKM`,
`okFacts`, from the calls' results `cacheQ`); every attempted Put tried (`attempted_tried`), so the cache's sources at `tried`
(`kmSrc_of_pendH_upd`); the timer (`AfterFunc`; `defer t.Stop()`); `MaxRev`; `cacheCollect`; `c.RequestProgress`;
`awaitProgress`; the cancel; `checkProgress`; `Check` (`checkOk_of_km`); and the cache's `Get` of the prefix at the
highest successful Put's revision under a timeout (with the pool's returned reader), which passes `checkGet`
(`getCheck_km_src`); `checked()`, its note `cacheNote`.

`cacheHistory` runs perclient's `History` at `2w` clients: `2w` within `int` is `RunCache.spec`'s premise
(watch.go:179), `wg.Add`'s `int32` counter is bounded by the live goroutines (`2 * threadBound GF ≤ 2^31`), and the
trace's `2^60` follows from `receiptBound GF ≤ 2^56`.
-/
module

public import Proof.AbstractBullets
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunCache
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cacheHistory
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.checkCacheLin
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cachePuts
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cacheNote
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CacheHistDefs
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.checked
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.cacheCollect
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.awaitProgress
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.checkProgress
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.checkGet
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.MaxRev
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Check
public import Spec.go_etcd_io.etcd.client.v3.WithPrefix
public import Spec.go_etcd_io.etcd.client.v3.WithRev
public import Spec.go_etcd_io.etcd.cache.v3.New
public import Spec.go_etcd_io.etcd.cache.v3.Cache__Watch
public import Spec.go_etcd_io.etcd.cache.v3.Cache__Get
public import Spec.go_etcd_io.etcd.cache.v3.Cache__RequestProgress
public import Spec.go_etcd_io.etcd.cache.v3.Cache__Close
public import Spec.context.WithTimeoutBackground
public import Spec.context.ErrAny
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.WritesKM
public import Perennial.Spec.time.AfterFunc
public import Perennial.Spec.time.Timer__Stop
public import Perennial.Proof.context.Link
public import Perennial.Proof.context.Results
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -4% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.cache.v3
open etcd_dist etcdstart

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

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 8192 in
theorem RunCache.wp_proof
    (wp_newClient : newClient.spec (GF := GF) (hG := hG))
    (wp_ended : ended.spec (GF := GF) (hG := hG))
    (wp_checked : checked.spec (GF := GF) (hG := hG))
    (wp_Get : kv.Get.spec (GF := GF) (hG := hG))
    (wp_Watch : Watch_dist.spec (GF := GF) (hG := hG))
    (wp_RP : RequestProgress_dist.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_WithPrefix : WithPrefix.spec (GF := GF) (hG := hG))
    (wp_WithRev : WithRev.spec (GF := GF) (hG := hG))
    (wp_CNew : ∀ [EM : EtcdModel GF], EtcdGrove.New.spec (GF := GF) (hG := hG))
    (wp_CWatch : ∀ [EM : EtcdModel GF], Cache.Watch.spec (GF := GF) (hG := hG))
    (wp_CRP : ∀ [EM : EtcdModel GF], Cache.RequestProgress.spec (GF := GF) (hG := hG))
    (wp_CGet : ∀ [EM : EtcdModel GF], Cache.Get.spec (GF := GF) (hG := hG))
    (wp_CClose : ∀ [EM : EtcdModel GF], Cache.Close.spec (GF := GF) (hG := hG))
    (wp_cacheHistory : cacheHistory.spec (GF := GF) (hG := hG))
    (wp_checkCacheLin : checkCacheLin.spec (GF := GF) (hG := hG))
    (wp_cachePuts : cachePuts.spec (GF := GF) (hG := hG))
    (wp_cacheNote : cacheNote.spec (GF := GF) (hG := hG))
    (wp_AfterFunc : time.AfterFunc.spec (GF := GF) (hG := hG))
    (wp_Stop : time.Timer.Stop.spec (GF := GF) (hG := hG))
    (wp_MaxRev : etcdstart.MaxRev.spec (GF := GF) (hG := hG))
    (wp_cacheCollect : cacheCollect.spec (GF := GF) (hG := hG))
    (wp_awaitProgress : awaitProgress.spec (GF := GF) (hG := hG))
    (wp_checkProgress : checkProgress.spec (GF := GF) (hG := hG))
    (wp_Check : etcdstart.Check.spec (GF := GF) (hG := hG))
    (wp_checkGet : checkGet.spec (GF := GF) (hG := hG)) :
    RunCache.spec (GF := GF) (hG := hG) := by
  intro π ρ eps nodes addrs ns nops ready hV Htb hpl H0 Hmul h2w Hrb hAs
  wp_start as ⟨Htok, #Heps, #Hnodes, #Hready, Hsh⟩
  iunfold cacheShare at Hsh
  icases Hsh with ⟨%Γ, %γkm, %γ, %Hf, #Hms, #Hlb, #Hmap, #Hpend, Hlib, #Hslots, Htoks, Hns⟩
  obtain ⟨Hauth, hγk, hrb63⟩ := Hf
  have Htb31 : threadBound GF ≤ 2 ^ 31 := by omega
  ihave #Hcci : _root_.Perennial.context.isClosedchanInit (GF := GF) $$ []
  · iapply _root_.Perennial.context.isClosedchanInit_of_init
    iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Pes : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart $$ []
  · iPkgInit
  ihave #Pcache : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.cache.v3 $$ []
  · iPkgInit
  ihave #Hall := client.ctxErrClientAllW_of wp_ErrAny hAs $$ Pctx
  ihave %Hnl := ownSlice_len $$ Hnodes
  have hnl : sint.Z nodes.len = (ns.length : Int) := by have := Hnl.1; word
  have hrb60 : receiptBound GF ≤ 2 ^ 60 := by omega
  have htb31 : 2 * threadBound GF ≤ 2 ^ 31 := by omega
  icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, Htok1⟩
  wp_auto_lc 1
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  -- `ccli, err := newClient(eps)`, at the table's watcher environment (`tableWEnv`, its stand-in tag at mode `off`)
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
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ
    iapply (threadTok_level0 (GF := GF)).2
    iframe
  subst Hcerr
  -- the client: a KV client and a watch client of the view, so the cache's at the adapter's model
  ihave ⟨%w, #Hwc⟩ := watchClient_of_new cl addrs (tableWEnv Γ addrs tg (Classical.choice hV)) Γ $$ [Hnc Hnp Hms]
  · iframe #
  ihave ⟨%api, #Hkc⟩ := kvClient_of_new cl addrs (tableWEnv Γ addrs tg (Classical.choice hV)) Γ $$ [Hnc Hnp Hms]
  · iframe #
  ihave #Hrs := kmReadSrc_of_pendH γkm γ $$ Hpend
  have hlf : (cachePfx : GoString) ≠ [] := by decide
  ihave #Hecl := isEtcdClient_of_dist wp_Get wp_Watch wp_RP cl api w addrs tg (Classical.choice hV) Γ Hauth γkm
    hγk _ hlf hpl.1 $$ [Pcli Ppb Pctx Hall Hkc Hwc Htg Hrs]
  · iframe #
  (try wp_auto)
  -- `c, err := cache.New(ccli, cachePrefix)`: the default configuration
  ihave #Hcopts : cfgOptsAt (GF := GF) slice.nil [] $$ []
  · iunfold cfgOptsAt
    iexists ([] : List GoFunc)
    isplitl
    · iapply ownSlice_nil
    isplitl
    · ipureintro; rfl
    imodintro
    iintro %i %f %g %Hf %Hg
    simp at Hf
  haveI : ThreadBoundLe GF (2 ^ 31 - cacheWgOwedMax) := ⟨by unfold cacheWgOwedMax; omega⟩
  wp_apply (wp_CNew (EM := client.etcdModelOfKV γkm) cl
      cachePfx slice.nil []) $$ []
    as %c %cerr Hnew
  · iframe #
    isplitr
    · ipureintro; intro _; exact ck_cfgDefault_bounded
    ipureintro; decide
  irevert Hnew
  unfold newCacheResult
  rw [if_pos ck_cfgDefault_valid]
  iintro Hnew
  icases Hnew with ⟨%Hcerr, %cf, %γrd, %γd, %γnn, #Hcf, %Hcfe, Hhandles⟩
  subst Hcerr
  (try wp_auto)
  iunfold cacheHandles at Hhandles
  icases Hhandles with ⟨Hrds, Hslots2, -, -, Hopen⟩
  -- two of `New`'s watch slots: the watch's, and the demux handle `RequestProgress` needs
  ihave ⟨Hslot, Hslot2, -⟩ : cacheWatchSlot (EM := client.etcdModelOfKV γkm) cf γd
      (sint.nat (cfgApply [] defaultConfigVal).HistoryWindowSize') ∗
    cacheWatchSlot (EM := client.etcdModelOfKV γkm) cf γd
      (sint.nat (cfgApply [] defaultConfigVal).HistoryWindowSize') ∗ True $$ [Hslots2]
  · have hmr : maxReaders - 2 = (maxReaders - 4) + 1 + 1 := by
      unfold maxReaders
      rw [sync.rwmutex.actualMaxReaders_unseal]
      decide
    rw [hmr]
    simp only [List.replicate_succ]
    icases BigSepL.bigSepL_cons.1 $$ Hslots2 with ⟨Hs, Hslots2⟩
    icases BigSepL.bigSepL_cons.1 $$ Hslots2 with ⟨Hs2, -⟩
    iframe Hs Hs2
  icases cacheWatchSlot_parts (EM := client.etcdModelOfKV γkm) _ _ _ $$ Hslot2 with ⟨Hdh, -⟩
  -- `defer c.Close()`: the defer chain, which needs the cache's whole "open" token
  ihave ⟨%dv, defer, #Hdv⟩ : iprop(∃ dv : GoFunc, defer ↦ dv ∗
      □ (∀ Ψ : val → IProp GF, cacheOpen (GF := GF) cf 1 -∗ ▷ (True -∗ Ψ #()) -∗
        WP (App (Val #dv) (Val #())) {{ Ψ }})) $$ [defer]
  · iexists _
    iframe defer
    iintro !> %Ψ Hop HΨ
    wp_auto
    wp_apply (wp_CClose (EM := client.etcdModelOfKV γkm) c cf γrd γd _) $$ [Hop] as -
    · iframe; iframe #
    (try wp_auto)
    iapply HΨ
    (try itrivial)
  (try wp_auto)
  -- `wctx, cancel := context.WithCancel(context.Background())`, `defer cancel()`
  wp_apply context.wp_Background
  wp_apply context.wp_WithCancel_Background iprop(True) $$ [$Pctx $Hcci]
    as %wctx %γc %cancel ⟨#Hcancel, #Hwctx, -, #Hwfrom⟩
  (try wp_auto)
  ihave ⟨%dv', defer, #Hdv'⟩ : iprop(∃ dv' : GoFunc, defer ↦ dv' ∗
      □ (∀ Ψ : val → IProp GF, cacheOpen (GF := GF) cf 1 -∗ ▷ (True -∗ Ψ #()) -∗
        WP (App (Val #dv') (Val #())) {{ Ψ }})) $$ [defer]
  · iexists _
    iframe defer
    iintro !> %Ψ Hop HΨ
    wp_auto
    wp_apply Hcancel $$ [] as -
    · itrivial
    (try wp_auto)
    wp_apply Hdv $$ [Hop]
    · iexact Hop
    (try wp_auto)
    iapply HΨ
    (try itrivial)
  iclear Hdv
  -- the watch's options: a prefix watch from revision `2`
  wp_apply wp_WithPrefix as %f1 #Hf1
  wp_apply wp_WithRev (W64 2) as %f2 #Hf2
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨Hosl, -⟩
  ipersist Hosl
  (try wp_auto)
  generalize hosl : slice.mk osl _ _ = optsSl
  have hfs : ([f1, zero_val GoFunc].set (sint.nat (W64 (0 + 1))) f2) = [f1, f2] := rfl
  ihave #Hopts : optsAt optsSl ([withPrefixM, withRevM (W64 2)] : List (OpFull → OpFull)) $$ []
  · iunfold optsAt
    iexists _
    iframe Hosl
    isplitr
    · ipureintro; rw [hfs]; rfl
    imodintro
    iintro %i %f %g %Hf %Hg
    rw [hfs] at Hf
    rcases i with _ | _ | i
    · cases Hf; cases Hg; iexact Hf1
    · cases Hf; cases Hg; iexact Hf2
    · simp at Hf
  -- `wch := c.Watch(wctx, cachePrefix, ...)`: the cache's watch contract, from revision `2`
  ihave Htok := (threadTok_level0 (GF := GF)).2 $$ [Hlt Htok1]
  · iframe
  wp_apply (wp_CWatch (EM := client.etcdModelOfKV γkm) c cf γrd γd _ wctx
      ({ Values := ∅, Deadline := none, Done_gn := γc, PDone := iprop(True) } :
        context.ContextDesc (IProp GF)) cachePfx optsSl
      ([withPrefixM, withRevM (W64 2)] : List (OpFull → OpFull)) 1)
    $$ [Hslot Hopen Htok] as %wch ⟨Hopen, Htok, %γw, #Hwch, Hcons⟩
  · iframe; iframe #
    ipureintro; exact (pfx_watch_opts _ hlf).2.2
  have hre : (withPrefixM (OpFull.getInit cachePfx)).base.rangeEnd =
      prefixRangeEnd cachePfx := by
    simp [op_simps, hlf]
  rw [hre, Hcfe.1]
  -- the readers' pool: `New`'s store readers, lent for level-`1` tokens, with this thread's deposited
  icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hl0, Htt1⟩
  icases (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).1 $$ Htt1 with ⟨Hl1, Htt2⟩
  have hN : threadBound GF ≤ (maxReaders - 1) + 2 := by
    unfold maxReaders; rw [sync.rwmutex.actualMaxReaders_unseal]; omega
  have hN0 : 0 < maxReaders - 1 := by
    unfold maxReaders; rw [sync.rwmutex.actualMaxReaders_unseal]; decide
  imod rd_alloc (cacheReader (EM := client.etcdModelOfKV γkm) cf) (maxReaders - 1)
      (cacheSlots (2 * ns.length) (sint.nat nops)) (cacheSlots_nodup _ _) hN ⊤ $$ Hrds Hl1
    with ⟨%γp, #Hpool, Hcloser, Htks⟩
  (try wp_auto)
  -- `ready()`
  wp_apply Hready
  (try wp_auto)
  -- `ops := cacheHistory(c, nodes, nops)`
  ihave Hst := BigSepL.bigSepL_sep_eqv_symm.1 $$ [Htoks Htks]
  · iframe Htoks Htks
  wp_apply (wp_cacheHistory c cf γrd γd _ nodes ns nops γkm γ γp (maxReaders - 1)
      (fun k hk => by rw [Hcfe.1]; exact (lf_keys k hk).1) hAs hrb63 htb31 h2w H0 (Or.inr hrb60))
    $$ [Hl0 Hlib Hst Hns] as %sl %hs ⟨%L, Hsl, -, #Hio, Hl0, HQ, %Hh⟩
  · iframe; iframe #
  obtain ⟨hhist, hlin, hlen, hcid⟩ := Hh
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  have hin : ∀ o ∈ hs, CacheIn ns.length o.ClientId' o.Input' := fun o ho => (hcid o ho).2.2
  -- the count: the calls used every slot
  icases opsSlots γkm γ γp ns.length hs $$ HQ with ⟨%ks, %HF, Hks, #Hfacts⟩
  icases BigSepL.bigSepL_sep_eqv.1 $$ Hks with ⟨Hsu, Hdn⟩
  icases slotsUsed_nodup γ ks $$ Hsu with ⟨%Hnd, #Htab⟩
  imod slotsUsed_mem γ (cacheSlots (2 * ns.length) (sint.nat nops)) ⊤ (fun _ _ => CoPset.mem_full) ks
    $$ Hslots Htab with %Hmem
  have hperm : (ks.map Prod.fst).Perm (cacheSlots (2 * ns.length) (sint.nat nops)) := by
    refine slots_perm Hnd (fun k hk => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
      exact Hmem p hp
    · rw [List.length_map, cacheSlots_length, ← HF.length_eq]
      have h1 : (0 : Int) ≤ sint.Z nops := H0
      have h2 : ((sint.nat nops : Nat) : Int) = sint.Z nops := by word
      have h3 : ((hs.length : Nat) : Int) = ((2 * ns.length * sint.nat nops : Nat) : Int) := by
        rw [hlen]; push_cast; rw [h2]
      exact_mod_cast h3
  ihave #Hatt := attempted_ops γ _ hs ks HF hperm $$ Hslots Htab
  -- the pool closes: this thread's level-`1` token back, and a reader for the last `Get`
  imod rd_close γp _ _ _ hN0 ⊤ (fun _ _ => CoPset.mem_full) $$ Hpool Hcloser [Hdn] with ⟨Hcrd, Hl1⟩
  · iapply rdDone_perm γp _ ks hperm $$ Hdn
  imod (lc_fupd_elim_later (E := ⊤) (P := cacheReader (EM := client.etcdModelOfKV γkm) cf))
    $$ Hlc1 Hcrd with Hcrd
  -- `if !checkCacheLin(ops)`: porcupine's verdict is `Ok`
  wp_apply (wp_checkCacheLin sl hs L hhist hlin) as %b %Hb
  · iframe #
  subst Hb
  (try wp_auto)
  -- `tried, oks := cachePuts(ops, len(nodes))`
  ihave %Hbox := opsIoOk_box L hs $$ Hio
  have hnlw : sint.Z nodes.len = ((ns.length : Nat) : Int) := hnl
  ihave #Hokf := okFacts γkm ns.length nodes.len hnlw hs $$ Hfacts
  wp_apply (wp_cachePuts sl hs DFrac.discard nodes.len (etcdstart.okFactKM γkm)
      (fun o ho _ => Hbox o ho))
    as %tsl %okSl %tried %oks ⟨-, Hts, -, Hos, -, #Hoks, %HT⟩
  · iframe #
  obtain ⟨hT1, hT2⟩ := HT
  imod ownSlice_persist _ _ _ $$ Hts with #Hts
  have hkeys0 := tried_keys (GF := GF) (sem := sem) (package_sem := inferInstance) ns.length nodes.len hnlw hs tried hin hT2
  have hpk : ∀ kv ∈ tried.map pairOf, cachePfx <+: kv.1 := by
    intro kv hkv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hkv
    exact (lf_keys _ (hkeys0 p hp)).1
  have hkeys : ∀ kv ∈ tried.map pairOf,
      keyPredForRange cachePfx (prefixRangeEnd cachePfx) kv.1 = true := by
    intro kv hkv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hkv
    exact (lf_keys _ (hkeys0 p hp)).2
  -- every attempted Put is tried: the cache's sources at `tried`
  ihave #Hcond : □ (∀ k v, attemptedPut γ k v ={⊤}=∗ ⌜(k, v) ∈ tried.map pairOf⌝) $$ []
  · imodintro
    iintro %k %v #Hap
    iunfold attemptedPut at Hap
    icases Hap with ⟨%m, %hm, #Hat⟩
    iunfold attempted at Hat
    icases Hat with ⟨%cc, %jj, #Hc⟩
    imod Hatt $$ %cc %jj %m Hc with %Ho
    obtain ⟨o, ho, -, x, hi, hk, hkey, hv⟩ := Ho
    imodintro
    ipureintro
    have := attempted_tried (GF := GF) (sem := sem) (package_sem := inferInstance) ns.length nodes.len hnlw hs
      tried hin hT1 m hm.1 o ho x hi hk hkey hv
    rw [hm.2.1, hm.2.2] at this
    exact this
  ihave #Hsrc := kmSrc_of_pendH_upd γkm γ (tried.map pairOf) $$ [Hpend Hcond]
  · iframe #
  -- `t := time.AfterFunc(readTimeout, cancel)`, `defer t.Stop()`
  wp_apply (wp_AfterFunc _ cancel) $$ [] as %t #Ht
  · wp_apply Hcancel $$ [] as -
    · itrivial
    ipureintro; exact isPanic_intoVal ()
  (try wp_auto)
  ihave ⟨%dv'', defer, #Hdv''⟩ : iprop(∃ dv'' : GoFunc, defer ↦ dv'' ∗
      □ (∀ Ψ : val → IProp GF, cacheOpen (GF := GF) cf 1 -∗ ▷ (True -∗ Ψ #()) -∗
        WP (App (Val #dv'') (Val #())) {{ Ψ }})) $$ [defer]
  · iexists _
    iframe defer
    iintro !> %Ψ Hop HΨ
    wp_auto
    wp_apply (wp_Stop t) $$ [] as %b -
    · iright; iexact Ht
    (try wp_auto)
    wp_apply Hdv' $$ [Hop]
    · iexact Hop
    (try wp_auto)
    iapply HΨ
    (try itrivial)
  iclear Hdv'
  -- `r := etcdstart.MaxRev(oks)`; `evs, ok := cacheCollect(wch, r)`
  wp_apply (wp_MaxRev okSl oks (DFrac.own 1)) $$ [Hos] as %m ⟨Hos, %Hm⟩
  · iframe
  (try wp_auto)
  wp_apply (wp_cacheCollect γkm (tried.map pairOf) cachePfx wch γw
      (prefixRangeEnd cachePfx) m hpk hkeys) $$ [Hcons]
    as %esl0 %ok0 Hcol
  · iframe; iframe #
  (try wp_auto)
  -- the end of the workload: `checked()`, its note, and the defers
  have hnote : ∀ o ∈ hs, ∃ y : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Output,
      o.Output' = etcd_txnlin.boxOut y := fun o ho => by
    obtain ⟨x, y, -, hy⟩ := Hbox o ho; exact ⟨y, hy⟩
  cases ok0
  · -- the watch ended before it reported every successful Put
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    wp_apply Hdv'' $$ [Hopen]
    · iexact Hopen
    (try wp_auto)
    iapply HΦ
    iapply (threadTok_level0 (GF := GF)).2
    iframe Hl0
    iapply (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).2
    iframe Hl1 Htt2
  ihave ⟨%evs0, %rs, %Hrs, Hes0, Hecap0, Hcons, Hcok0⟩ := Hcol $$ %rfl
  (try wp_auto)
  -- `c.RequestProgress(wctx)`
  wp_apply (wp_CRP (EM := client.etcdModelOfKV γkm) c cf γrd γd _ _) $$ [Hdh] as Hdh
  · iframe; iframe #
  (try wp_auto)
  -- `p, evs, ok := awaitProgress(wch, evs)`, then `cancel()`
  wp_apply (wp_awaitProgress γkm (tried.map pairOf) cachePfx wch γw
      (prefixRangeEnd cachePfx) m esl0 evs0 rs hpk hkeys Hrs.1 Hrs.2)
    $$ [Hcons Hes0 Hecap0 Hcok0] as %p %esl %ok Hap
  · iframe; iframe #
  (try wp_auto)
  wp_apply Hcancel $$ [] as -
  · itrivial
  (try wp_auto)
  cases ok
  · -- the watch ended before a progress notification
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    wp_apply Hdv'' $$ [Hopen]
    · iexact Hopen
    (try wp_auto)
    iapply HΦ
    iapply (threadTok_level0 (GF := GF)).2
    iframe Hl0
    iapply (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).2
    iframe Hl1 Htt2
  ihave ⟨%evs, Hes, Hcok, %Hp⟩ := Hap $$ %rfl
  icases etcdstart.collectOk_elim _ _ _ _ $$ Hcok with ⟨%Hcp, #Hcr⟩
  imod ownSlice_persist _ _ _ $$ Hes with #Hes
  (try wp_auto)
  -- `checkProgress(evs, p)`
  wp_apply (wp_checkProgress esl evs p (fun i e h => (Hcp.2.2 i e h).2.1) Hp) $$ []
  · iframe #
  (try wp_auto)
  ihave %HCk := etcdstart.checkOk_of_km γkm tried m evs oks Hm.2 $$ []
  · iframe Hoks
    iapply (etcdstart.collectOk_intro _ _ _ _ Hcp) $$ Hcr
  imod ownSlice_persist _ _ _ $$ Hos with #Hos
  (try wp_auto)
  wp_apply (wp_Check go!"dist cache" go!"Put" esl tsl okSl evs tried oks HCk) $$ []
  · iframe #
  (try wp_auto)
  -- `if r != 0`: the cache's Get of the prefix at `r`
  wp_if_destruct
  · (try wp_auto)
    wp_apply wp_checked as %r -
    (try wp_auto)
    wp_apply (wp_cacheNote sl hs DFrac.discard nodes.len hnote) $$ [] as %note -
    · iframe #
    (try wp_auto)
    wp_apply Hdv'' $$ [Hopen]
    · iexact Hopen
    (try wp_auto)
    iapply HΦ
    iapply (threadTok_level0 (GF := GF)).2
    iframe Hl0
    iapply (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).2
    iframe Hl1 Htt2
  · have hm0 : m ≠ W64 0 := by simpa using Hif
    have hm1 : 1 ≤ sint.Z m := by
      have h0 := Hm.1
      have : sint.Z m ≠ 0 := fun h => hm0 (by word)
      omega
    have hme : sint.Z m ≤ 1 + evs.length := by
      rcases Hcp.1 with h | h
      · exact absurd h hm0
      · exact h
    -- `gctx, gcancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)`
    wp_apply context.wp_Background
    (try wp_auto)
    wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
      as %gctx %gcd %gcancel ⟨#Hgcancel, #Hgctx, #Hgce, #Hgic, #HgC⟩
    (try wp_auto)
    -- the Get's options: the prefix at revision `r`
    wp_apply wp_WithPrefix as %g1 #Hg1
    wp_apply wp_WithRev m as %g2 #Hg2
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %gsl ⟨Hgsl, -⟩
    ipersist Hgsl
    (try wp_auto)
    generalize hgsl : slice.mk gsl _ _ = gOptsSl
    have hgfs : ([g1, zero_val GoFunc].set (sint.nat (W64 (0 + 1))) g2) = [g1, g2] := rfl
    ihave #Hgopts : optsAt gOptsSl ([withPrefixM, withRevM m] : List (OpFull → OpFull)) $$ []
    · iunfold optsAt
      iexists _
      iframe Hgsl
      isplitr
      · ipureintro; rw [hgfs]; rfl
      imodintro
      iintro %i %f %g %Hf %Hg
      rw [hgfs] at Hf
      rcases i with _ | _ | i
      · cases Hf; cases Hg; iexact Hg1
      · cases Hf; cases Hg; iexact Hg2
      · simp at Hf
    imod monoNatLbOwn_0 (GF := GF) cf.γs.rev with #Hlb0'
    obtain ⟨hgre, hgrev, hgnp⟩ := pfx_get_opts _ hlf m
    ihave #Hr0 := etcdReached_zero (GF := GF) (EM := client.etcdModelOfKV γkm)
    -- `gresp, err := c.Get(gctx, cachePrefix, ...)`, with the pool's returned reader
    wp_apply (wp_CGet (EM := client.etcdModelOfKV γkm) c cf γrd γd _ (W64 0) gctx gcd cachePfx
        gOptsSl ([withPrefixM, withRevM m] : List (OpFull → OpFull)) (W64 0)) $$ [$Hl0 Hcrd]
      as %gresp %gerr ⟨Hl0, Hcrd, Hgres⟩
    · iframe; iframe #
      isplitr
      · ipureintro; exact hgnp
      unfold storeRevLb; rw [show sint.nat (W64 0) = 0 from rfl]; iexact Hlb0'
    (try wp_auto)
    -- `gcancel()`
    wp_apply Hgcancel
    (try wp_auto)
    icases cacheGetResult_cases (EM := client.etcdModelOfKV γkm) _ _ _ _ _ _ _ _ $$ Hgres with
      (⟨%Hnull, Hgerr⟩ | ⟨%Hgnil, Hgok⟩)
    · -- an error: the workload ends
      ihave #Prpc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
      · iPkgInit
      ihave %Hne := cacheGetErr_ne_nil (EM := client.etcdModelOfKV γkm) cf (W64 0) gcd cachePfx _
        gerr $$ Pcache Prpc Hgerr
      cases gerr with
      | nil => exact absurd rfl Hne
      | ok e =>
        wp_auto
        wp_apply wp_ended as %r -
        (try wp_auto)
        wp_apply Hdv'' $$ [Hopen]
        · iexact Hopen
        (try wp_auto)
        iapply HΦ
        iapply (threadTok_level0 (GF := GF)).2
        iframe Hl0
        iapply (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).2
        iframe Hl1 Htt2
    · -- the answer: etcd's state under the prefix at `r`, which passes `checkGet`
      subst Hgnil
      icases cacheGetOk_rev (EM := client.etcdModelOfKV γkm) _ _ _ _ _ _ hm0 $$ Hgok with
        ⟨%hdr, %kvsSl, %m', Hresp, Hkvs, Hkcap, Hst⟩
      irevert Hst
      rw [Hcfe.1]
      iintro Hst
      imod etcd_cache.getCheck_km_src γkm (tried.map pairOf) cachePfx hlf evs m m'
          (fun i e h => ⟨(Hcp.2.2 i e h).2.1, (Hcp.2.2 i e h).2.2⟩) hpk hm1 hme
        $$ Hsrc Hcr Hst with ⟨%s, %Hs, #Hv⟩
      obtain ⟨HCG, Hlen, Hrange⟩ := Hs
      irevert Hkvs
      try simp only []
      rw [hre, Hrange]
      iintro Hkvs
      imod ownSlice_persist _ _ _ $$ Hkvs with #Hkvs
      ihave #Hhold := etcd_cache.kvsHold_of_vals m' s Hlen $$ Hv
      wp_auto
      ihave #Hhold' : kvsHold (GF := GF) (m'.map Prod.snd) s $$ []
      · iunfold kvsHold
        iunfold etcd_cache.kvsHold at Hhold
        iexact Hhold
      wp_apply (wp_checkGet esl evs m kvsSl (m'.map Prod.snd) s HCG) $$ []
      · iframe #
      (try wp_auto)
      wp_apply wp_checked as %r -
      (try wp_auto)
      wp_apply (wp_cacheNote sl hs DFrac.discard nodes.len hnote) $$ [] as %note -
      · iframe #
      (try wp_auto)
      wp_apply Hdv'' $$ [Hopen]
      · iexact Hopen
      (try wp_auto)
      iapply HΦ
      iapply (threadTok_level0 (GF := GF)).2
      iframe Hl0
      iapply (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).2
      iframe Hl1 Htt2

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
