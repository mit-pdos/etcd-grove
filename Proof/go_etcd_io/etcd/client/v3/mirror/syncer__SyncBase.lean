/-
Proof of `Spec/go_etcd_io/etcd/client/v3/mirror/syncer__SyncBase.lean`. Lean-first (no Rocq counterpart).

The goroutine's loop keeps one invariant (`IH`): for every state the caller's read may give, once at the syncer's
revision, the prefix's copy is what the pages sent so far hold followed by the scope from the next start key. It holds
before the first page, and each page moves one page from the scope to the copy (`mirror_page`), the store it was read
from being any other's at that revision (`mirrorReadLaw`).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.mirror.syncer__SyncBase
public import Spec.go_etcd_io.etcd.client.v3.WithSortRes
public import Spec.go_etcd_io.etcd.client.v3.WithLimit
public import Spec.go_etcd_io.etcd.client.v3.WithRev
public import Spec.go_etcd_io.etcd.client.v3.WithFromKey
public import Spec.go_etcd_io.etcd.client.v3.WithRange
public import Spec.go_etcd_io.etcd.client.v3.GetPrefixRangeEnd
public import Proof.go_etcd_io.etcd.client.v3.InvOpLemmas
public import Proof.go_etcd_io.etcd.client.v3.mirror.Page

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 client mirror

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.mirror.Assumptions]

set_option maxHeartbeats 3200000 in
theorem syncer.SyncBase.wp_proof (wp_Get : kv.Get.specO (GF := GF) (hG := hG))
    (wp_WithLimit : WithLimit.spec (GF := GF) (hG := hG))
    (wp_WithRev : WithRev.spec (GF := GF) (hG := hG))
    (wp_WithSort : WithSort.specRes (GF := GF) (hG := hG))
    (wp_WithFromKey : WithFromKey.spec (GF := GF) (hG := hG))
    (wp_WithRange : WithRange.spec (GF := GF) (hG := hG))
    (wp_GetPrefixRangeEnd : GetPrefixRangeEnd.spec (GF := GF) (hG := hG)) :
    syncer.SyncBase.spec (GF := GF) (hG := hG) := by
  intro s cl γk dup p rev ctx cd Q
  wp_start as ⟨Hlt, #Hs, Hrev, #Hcl, #Hctx, #Hce, #Hsort, #Hau, #Hlaw, %Hpre⟩
  obtain ⟨Hrev0, Hplen⟩ := Hpre
  iunfold isSyncer at Hs
  icases Hs with ⟨#Hc, #Hp⟩
  iunfold mirrorClient at Hcl
  icases Hcl with ⟨%api, #Hkvf, #Hkv⟩
  iunfold mirrorReadLaw at Hlaw
  icases Hlaw with ⟨#Hpos, #Hagree⟩
  (try wp_auto)
  wp_apply chan.wp_make2 (V := Loc) as %rch %γr ⟨#Hrch, %_, Horc⟩
  · ipureintro; decide
  wp_apply chan.wp_make2 (V := GoInterface) as %ech %γe ⟨#Hech, %_, Hoec⟩
  · ipureintro; decide
  -- the ghost lists: the accumulated copies, the number of responses
  imod mono_list_own_alloc (GF := GF) [([] : List EtcdKv)] with ⟨%γa, Haccs, #Hlb0⟩
  imod dghostVar_alloc (GF := GF) (0 : Nat) with ⟨%γf, Hfin⟩
  ihave #Hidx0 := monoListIdxOwn_get (GF := GF) 0 ([] : List EtcdKv) rfl $$ Hlb0
  -- the channels' protocols (the responses' needs no revision, the errors' the one chosen below)
  imod start_spsc (V := Loc) rch (mirrorPage (GF := GF) ⟨⟨γr, γr.1, γr.1⟩, ⟨γr, γr.1, γr.1⟩, γa, γf⟩)
    (fun sent => mirrorFin ⟨⟨γr, γr.1, γr.1⟩, ⟨γr, γr.1, γr.1⟩, γa, γf⟩ sent.length) γr $$ Hrch [Horc]
    with ⟨%γrs, #Hrsp, Hrprod, Hrcons⟩
  · iright; iexact Horc
  -- the error channel's protocol, at the revision `R` (the pages' predicates only read `accs` and `fin`)
  have Hestart : ∀ R : w64, ⊢ isChan ech γe GoInterface -∗ ownChan γe GoInterface (.Buffered []) ={⊤}=∗
      ∃ γes : SpscNames, isMirrorErr (GF := GF) ⟨γrs, γes, γa, γf⟩ Q p R ech ∗
        spscProducer γes ([] : List GoInterface) ∗ spscConsumer γes ([] : List GoInterface) := by
    intro R
    iintro #Hech Hoec
    imod start_spsc (V := GoInterface) ech (fun _ (e : GoInterface) => iprop(⌜e ≠ GoInterface.nil⌝))
      (fun sent => iprop(⌜sent ≠ []⌝ ∨ mirrorDone ⟨γrs, γrs, γa, γf⟩ Q p R)) γe $$ Hech [Hoec]
      with ⟨%γes, #Hesp, Hp, Hc⟩
    · iright; iexact Hoec
    imodintro
    iexists γes
    iframe Hp Hc
    have h : isMirrorErr (GF := GF) ⟨γrs, γes, γa, γf⟩ Q p R ech = isSpsc γes ech
      (fun _ (e : GoInterface) => iprop(⌜e ≠ GoInterface.nil⌝))
      (fun sent => iprop(⌜sent ≠ []⌝ ∨ mirrorDone ⟨γrs, γrs, γa, γf⟩ Q p R)) := by
      unfold isMirrorErr mirrorDone mirrorFin; rfl
    rw [h]
    iexact Hesp
  have Hpages : ∀ γes : SpscNames, isMirrorPages (GF := GF) ⟨γrs, γes, γa, γf⟩ rch =
      isSpsc γrs rch (mirrorPage ⟨⟨γr, γr.1, γr.1⟩, ⟨γr, γr.1, γr.1⟩, γa, γf⟩)
        (fun sent => mirrorFin ⟨⟨γr, γr.1, γr.1⟩, ⟨γr, γr.1, γr.1⟩, γa, γf⟩ sent.length) := by
    intro γes; unfold isMirrorPages mirrorPage mirrorFin; rfl
  -- the revision: the one asked, or the current one of a read
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun v => iprop(levelTok 0 ∗ s_ptr ↦ s ∗ ctx_ptr ↦ GoInterface.ok ctx ∗ respchan_ptr ↦ rch ∗
      errchan_ptr ↦ ech ∗ ∃ R : w64, syncerRev s ↦ R ∗ ⌜0 ≤ sint.Z R ∧ (rev ≠ W64 0 → R = rev)⌝ ∗
      ((⌜v = executeVal⌝ ∗ ⌜1 ≤ sint.Z R⌝ ∗ «$res0_ptr» ↦ zero_val GoChan ∗ «$res1_ptr» ↦ zero_val GoChan ∗
          spscProducer γrs ([] : List Loc) ∗ ownChan γe GoInterface (.Buffered []) ∗ dghostVar γf (DFrac.own 1) 0) ∨
        (⌜v = returnVal #()⌝ ∗ «$res0_ptr» ↦ rch ∗ «$res1_ptr» ↦ ech ∗
          ∃ γes : SpscNames, isMirrorPages (GF := GF) ⟨γrs, γes, γa, γf⟩ rch ∗
            isMirrorErr ⟨γrs, γes, γa, γf⟩ Q p R ech ∗ spscConsumer γes ([] : List GoInterface)))))
    $$ [Hlt Hrev «$res0» «$res1» s ctx respchan errchan Hoec Hrprod Hfin]
  · wp_if_destruct
    · -- a read of the current revision
      wp_pures
      (try wp_auto)
      wp_bind (If _ _ _)
      iapply wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ s_ptr ↦ s ∗ ∃ c : GoString, checkPath_ptr ↦ c ∗
        ⌜c.length ≤ etcdKeyMax⌝)) $$ [s checkPath]
      · wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
        wp_if_destruct
        all_goals
          (try wp_auto)
          iframe s
          try (isplitr; (ipureintro; rfl))
          iexists _
          iframe checkPath
          ipureintro
          first | exact Hplen | decide
      iintro %v ⟨%Hv, s, %c, checkPath, %Hc⟩
      subst Hv
      (try wp_auto)
      ihave #Hno : optsAtRes (GF := GF) slice.nil [] iprop(True) $$ []
      · unfold optsAtRes
        iexists []
        isplitr
        · iapply ownSlice_nil
        isplitr
        · ipureintro; rfl
        imodintro
        iintro %i %f %g %Hf %Hg
        simp at Hf
      have hn1 : ¬ opGetPanics [] ∧ (opGetModel c []).t = W64 1 := by
        simp [opGetPanics, opGetModel, opFold, OpFull.getInit, OpFull.newOp]
      have hn2 : (rangeWireOf (opGetModel c [])).base.serializable = false := by
        simp [rangeWireOf, opGetModel, opFold, OpFull.getInit, OpFull.newOp, OpModel.zero]
      have hn3 : opSizeOk (opGetModel c []) :=
        opSizeOk_opGetModel (K := etcdKeyMax) (E := 0) (V := 0) (optsKeep_nil _ _ _) Hc (by decide)
      wp_apply (wp_mirror_get wp_Get api γk dup ctx cd c slice.nil [] iprop(True) Q hn1 hn2 hn3) $$ [Hlt]
        as %resp %err ⟨Hlt, -, Hout⟩
      · iframe Hlt
        iframe #
      (try wp_auto)
      icases Hout with (⟨%Herr, %m, %σ, #Hm, -, #HQ, %Hs⟩ | %Herr)
      · subst Herr
        (try wp_auto)
        ihave %Hr1 := Hpos $$ %σ HQ
        ihave ⟨%_, ⟨%h, #HH, #Hhr⟩, #HM⟩ := rangeRespMsg_hdr resp m $$ Hm
        (try wp_auto)
        obtain ⟨-, -, hrv, hfit, -⟩ := Hs
        have hfit' := hfit.lt
        have hR : sint.Z m.hdr.revision = (σ.rev : Int) := by rw [hrv]; word
        iframe Hlt s ctx respchan errchan
        iexists m.hdr.revision
        iframe Hrev
        isplitr
        · ipureintro; exact ⟨by omega, fun h => absurd rfl h⟩
        ileft
        iframe
        ipureintro
        exact ⟨rfl, by omega⟩
      · obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
          cases err with
          | nil => exact absurd rfl Herr
          | ok i => exact ⟨i, rfl⟩
        (try wp_auto)
        imod Hestart (W64 0) $$ Hech Hoec with ⟨%γes, #Hpe, Heprod, Hecons⟩
        iunfold isMirrorErr at Hpe
        wp_apply wp_spsc_send γes ech _ _ [] (GoInterface.ok ei) $$ [$Hpe $Heprod] as Heprod
        · ipureintro; exact Herr
        (try wp_auto)
        imod dghostVar_persist _ _ _ $$ Hfin with #Hfin
        wp_apply wp_spsc_close γrs rch _ _ ([] : List Loc) $$ [$Hrsp $Hrprod]
        · unfold mirrorFin; iexact Hfin
        (try wp_auto)
        wp_apply wp_spsc_close γes ech _ _ ([] ++ [GoInterface.ok ei]) $$ [$Hpe $Heprod]
        · ileft; ipureintro; simp
        (try wp_auto)
        iframe Hlt s ctx respchan errchan
        iexists W64 0
        iframe Hrev
        isplitr
        · ipureintro; exact ⟨by decide, fun h => absurd rfl h⟩
        iright
        iframe «$res0» «$res1»
        isplitr
        · ipureintro; rfl
        iexists γes
        rw [Hpages γes]
        iunfold isMirrorErr
        iframe Hrsp Hpe Hecons
    · iframe Hlt s ctx respchan errchan
      iexists rev
      iframe Hrev
      isplitr
      · ipureintro; exact ⟨Hrev0, fun _ => rfl⟩
      ileft
      iframe
      ipureintro
      first | word | (refine ⟨rfl, ?_⟩; word)
  iintro %v ⟨Hlt, s, ctx, respchan, errchan, %R, Hrev, %HR, Hc⟩
  icases Hc with (⟨%Hv, %HR1, Hres0, Hres1, Hrprod, Hoec, Hfin⟩ | ⟨%Hv, Hres0, Hres1, %γes, #Hpg, #Hpe, Hecons⟩)
  · subst Hv
    ipersist Hrev
    imod Hestart R $$ Hech Hoec with ⟨%γes, #Hpe, Heprod, Hecons⟩
    ipersist s
    ipersist ctx
    ipersist respchan
    ipersist errchan
    (try wp_auto)
    wp_apply wp_fork_level0 $$ [Haccs Hfin Hrprod Heprod]
    · iintro Hlt
      (try wp_auto)
      wp_apply wp_with_defer as %defer defer
      (try wp_auto)
      -- the options
      wp_apply wp_WithLimit as %f0 #H0
      wp_apply wp_WithRev as %f1 #H1
      wp_apply wp_WithSort as %f2 ⟨%Rs, HRs, #H2⟩
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %l3 ⟨Hsl, Hslc⟩
      (try wp_auto)
      -- the start key and the last option: both branches, one state
      wp_bind (If _ _ _)
      iapply wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ sl : GoSlice, opts_ptr ↦ sl ∗
        optsAtRes sl (mirrorGs p R) Rs ∗ key_ptr ↦ mirrorStart p)) $$ [key opts Hsl Hslc]
      · iapply wp_fupd
        wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hslen
        wp_if_destruct
        · have hp0 : p = [] := List.length_eq_zero_iff.1 (by word)
          subst hp0
          (try wp_auto)
          wp_apply wp_WithFromKey as %f3 #H3
          wp_apply wp_slice_literal (l := [f3])
          isplitr
          · ipureintro; rfl
          iintro %l1 ⟨Hsl1, -⟩
          (try wp_auto)
          wp_apply wp_slice_append $$ [$Hsl $Hslc $Hsl1] as %sl ⟨Hsl, -, -⟩
          (try wp_auto)
          ipersist Hsl
          imodintro
          isplitr
          · ipureintro; rfl
          iexists sl
          simp only [show sint.nat (W64 (0 + 1)) = 1 from rfl, show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl,
            List.set_cons_succ, List.set_cons_zero, List.cons_append, List.nil_append]
          unfold mirrorStart mirrorGs
          simp only [↓reduceIte]
          isplitl [opts]
          · iexact opts
          isplitr [key]
          · iapply mirrorOpts $$ H0 H1 H2 H3 Hsl
          rw [show W8 0 = 0#8 from by decide]
          iexact key
        · have hp0 : p ≠ [] := by rintro rfl; simp_all
          (try wp_auto)
          wp_apply wp_GetPrefixRangeEnd
          wp_apply wp_WithRange as %f3 #H3
          wp_apply wp_slice_literal (l := [f3])
          isplitr
          · ipureintro; rfl
          iintro %l1 ⟨Hsl1, -⟩
          (try wp_auto)
          wp_apply wp_slice_append $$ [$Hsl $Hslc $Hsl1] as %sl ⟨Hsl, -, -⟩
          (try wp_auto)
          ipersist Hsl
          imodintro
          isplitr
          · ipureintro; rfl
          iexists sl
          simp only [show sint.nat (W64 (0 + 1)) = 1 from rfl, show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl,
            List.set_cons_succ, List.set_cons_zero, List.cons_append, List.nil_append]
          unfold mirrorStart mirrorGs
          simp only [hp0, ↓reduceIte]
          isplitl [opts]
          · iexact opts
          isplitr [key]
          · iapply mirrorOpts $$ H0 H1 H2 H3 Hsl
          iexact key
      iintro %v ⟨%Hv, %sl, opts, #Hopts, key⟩
      subst Hv
      (try wp_auto)
      -- the loop: what is sent is the copy up to the next start key
      ihave HI : iprop(∃ (st : GoString) (sent : List Loc) (accs : List (List EtcdKv)) (acc : List EtcdKv),
          key_ptr ↦ st ∗ spscProducer γrs sent ∗ monoListAuthOwn γa 1 accs ∗
          ⌜accs[sent.length]? = some acc ∧ accs.length = sent.length + 1 ∧ p <+: st ∧ st ≠ [] ∧
            st.length ≤ etcdKeyMax + 1⌝ ∗
          □ (∀ σ : KVState, □ Q σ -∗ ⌜sint.Z R ≤ (σ.rev : Int) →
            mirrorKvs p (σ.at (sint.nat R)) = acc ++ k8s.fromL (σ.at (sint.nat R)) p true st⌝)) $$ [key Hrprod Haccs]
      · iexists mirrorStart p, [], [[]], []
        iframe key Hrprod Haccs
        isplitr
        · ipureintro
          refine ⟨rfl, rfl, mirrorStart_prefix p, ?_, ?_⟩
          · unfold mirrorStart; split <;> simp_all
          · unfold mirrorStart; split
            · decide
            · omega
        imodintro
        iintro %σ -
        ipureintro
        intro _
        rw [mirrorKvs_fromL, List.nil_append]
      wp_for HI
      icases HI with ⟨key, Hrprod, Haccs, %Hpure, #Hinv⟩
      obtain ⟨hacc, hal, hpst, hst0, hstl⟩ := Hpure
      (try simp only [eq_self_iff_true, _root_.decide_true, ↓reduceIte])
      (try wp_auto)
      have hgs := mirrorGs_ok p st R
      have hser : (rangeWireOf (opGetModel st (mirrorGs p R))).base.serializable = false := by
        rw [rangeWireOf_mirror p st R hst0]; rfl
      wp_apply (wp_mirror_get wp_Get api γk dup ctx cd st sl (mirrorGs p R) Rs Q hgs hser
        (mirror_opSizeOk p st R Hplen hstl)) $$ [Hlt HRs] as %resp %err ⟨Hlt, HRs, Hout⟩
      · iframe Hlt HRs
        iframe #
      (try wp_auto)
      icases Hout with (⟨%Herr, %m, %σ, #Hm, Hcaps, #HQ, %Hs⟩ | %Herr)
      · -- a page: sent, the copy extended
        subst Herr
        (try wp_auto)
        have hans : pageAns p st R σ m := pageAns_of p st R σ m HR1 hpst hst0 Hs.1 Hs.2.1 Hs.2.2.2.1 Hs.2.2.2.2
        obtain ⟨hrv, hfit, hlast, hmore⟩ := hans
        ihave ⟨%_, -, #HM⟩ := rangeRespMsg_hdr resp m $$ Hm
        ihave #Hlb1 := monoListLbOwn_get _ _ _ $$ Haccs
        ihave #Hidx1 := monoListIdxOwn_get (GF := GF) sent.length acc hacc $$ Hlb1
        imod monoListAuthOwn_update_app [acc ++ m.kvs] $$ Haccs with ⟨Haccs, #Hlb2⟩
        have hacc2 : (accs ++ [acc ++ m.kvs])[sent.length + 1]? = some (acc ++ m.kvs) := by
          rw [← hal]; simp
        ihave #Hidx2 := monoListIdxOwn_get (GF := GF) (sent.length + 1) (acc ++ m.kvs) hacc2 $$ Hlb2
        ihave %hinv := Hinv $$ %σ HQ
        wp_apply wp_spsc_send γrs rch _ _ sent resp $$ [$Hrsp $Hrprod] as Hrprod
        · unfold mirrorPage
          iexists m, acc
          simp only [Int.toNat_natCast]
          iframe Hm Hidx1 Hidx2
        (try wp_auto)
        cases hmr : m.more with
        | false =>
          -- the last page: the copy is complete
          (try wp_auto)
          wp_for_post
          imod dghostVar_update (sent.length + 1) _ _ $$ Hfin with Hfin
          imod dghostVar_persist _ _ _ $$ Hfin with #Hfin
          wp_apply wp_spsc_close γes ech _ _ ([] : List GoInterface) $$ [Heprod]
          · iunfold isMirrorErr at Hpe
            iframe Hpe Heprod
            iright
            unfold mirrorDone mirrorFin
            iexists sent.length + 1, acc ++ m.kvs
            iframe Hfin Hidx2
            unfold mirrorBase
            iexists σ
            iframe HQ
            ipureintro
            refine ⟨HR1, hrv, hfit, ?_⟩
            rw [hinv hrv, hlast hmr]
          (try wp_auto)
          wp_apply wp_spsc_close γrs rch _ _ (sent ++ [resp]) $$ [$Hrsp $Hrprod]
          · unfold mirrorFin
            simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
            iexact Hfin
          (try wp_auto)
          iframe Hlt
        | true =>
          -- more: the next start key
          obtain ⟨kv, hkv, hkl, hkp, hnext⟩ := hmore hmr
          ihave ⟨%ksl, %ps, %pl, %kys, #HK, #Hps, %Hpl, #Hpk, #Hks, Hcap⟩ := rangeRespMsg_last resp m kv hkv $$ [$Hm $Hcaps]
          ihave %Hpsl := ownSlice_len _ _ _ $$ Hps
          (try wp_auto)
          have hi : (sint.Z (ksl.len - W64 1)).toNat = ps.length - 1 := by word
          rw [if_pos (by word)]
          wp_apply (wp_load_slice_index ksl _ ps DFrac.discard pl (by word)) $$ [] as -
          · iframe Hps; ipureintro; rw [hi]; exact Hpl.2
          (try wp_auto)
          wp_apply wp_slice_literal (l := [W8 0])
          isplitr
          · ipureintro; rfl
          iintro %l1 ⟨Hsl1, -⟩
          (try wp_auto)
          wp_apply wp_slice_append_dfrac kys kv.key DFrac.discard _ [W8 0] (DFrac.own 1) $$ [$Hks $Hcap $Hsl1]
            as %ks' ⟨Hks', -, -⟩
          · ipureintro; exact DFrac.valid_discard
          (try wp_auto)
          wp_apply (wp_bytes_to_string ks' (kv.key ++ [W8 0])) $$ [$Hks'] as -
          (try wp_auto)
          wp_for_post
          iframe
          iexists kv.key ++ [W8 0], sent ++ [resp], accs ++ [acc ++ m.kvs], acc ++ m.kvs
          iframe key Hrprod Haccs
          isplitr
          · ipureintro
            refine ⟨by simpa using hacc2, by simp [hal], hkp.trans (List.prefix_append _ _), by simp, by simp; omega⟩
          imodintro
          iintro %σ' #HQ'
          ihave %hag := Hagree $$ %σ %σ' %(sint.nat R) HQ HQ'
          ipureintro
          intro hr'
          rw [← hag (by word) (by word), hinv hrv, hnext, List.append_assoc]
      · -- the read failed: its error, and the end
        obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
          cases err with
          | nil => exact absurd rfl Herr
          | ok i => exact ⟨i, rfl⟩
        (try wp_auto)
        iunfold isMirrorErr at Hpe
        wp_apply wp_spsc_send γes ech _ _ [] (GoInterface.ok ei) $$ [$Hpe $Heprod] as Heprod
        · ipureintro; exact Herr
        (try wp_auto)
        wp_for_post
        wp_apply wp_spsc_close γes ech _ _ ([] ++ [GoInterface.ok ei]) $$ [$Hpe $Heprod]
        · ileft; ipureintro; simp
        (try wp_auto)
        imod dghostVar_update sent.length _ _ $$ Hfin with Hfin
        imod dghostVar_persist _ _ _ $$ Hfin with #Hfin
        wp_apply wp_spsc_close γrs rch _ _ sent $$ [$Hrsp $Hrprod]
        · unfold mirrorFin; iexact Hfin
        (try wp_auto)
        iframe Hlt
    iapply HΦ
    iframe Hlt
    iexists ⟨γrs, γes, γa, γf⟩, R
    rw [Hpages γes]
    iframe Hrev Hrsp Hpe Hecons
    isplitr
    · ipureintro; exact HR
    iunfold mirrorRecv
    iexists []
    iframe Hrcons Hidx0
    ipureintro; rfl
  · subst Hv
    ipersist Hrev
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iexists ⟨γrs, γes, γa, γf⟩, R
    iframe Hrev Hpg Hpe Hecons
    isplitr
    · ipureintro; exact HR
    iunfold mirrorRecv
    iexists []
    iframe Hrcons Hidx0
    ipureintro; rfl

end proof

end EtcdGrove
end Perennial
