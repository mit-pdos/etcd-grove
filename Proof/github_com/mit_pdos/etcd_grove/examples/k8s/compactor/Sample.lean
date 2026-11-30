/-
The proof of `Spec/github_com/mit_pdos/etcd_grove/examples/k8s/compactor/Sample.lean`. Lean-first.

`check.lean`'s proof on the shared cluster, recording instead of comparing:
- the samples: a loop keeping `last` (ghost) a lower bound of the compactor's revision (`compactRevLb`) and the
  samples so far `MonoFrom 0` up to it;
- the first `Get` (through `kv.Get.spec` on the client's `isKv` at `dup = false`): the stopped revision's reached
  bound below a lower bound of the history (`k8s_dist.revOk_lbD`), so the read state's revision, the reply's header,
  is at least it (`k8s_dist.readAu_checkD`); the key's value, if present, is `FormatInt c` for a `c` that is `0` or
  reached;
- the second `Get`: the same at `c`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Sample
public import Spec.k8s_io.apiserver.pkg.storage.etcd3.compactor__CompactRevision
public import Spec.k8s_io.apiserver.pkg.storage.etcd3.compactor__Stop
public import Spec.go_etcd_io.etcd.client.v3.kv__Get
public import Perennial.Spec.context.Background
public import Perennial.Proof.time.Link
public import Proof.go_etcd_io.etcd.client.v3.ClientCallLaws
public import Proof.go_etcd_io.etcd.client.v3.InvOpLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_compactor

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver k8s

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [sync_sem : sync.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Assumptions]

/-- A nonzero length that is not negative is positive. -/
theorem Sample.len_pos (s : w64) (h : ¬ s = W64 0) (h0 : 0 ≤ sint.Z s) : 0 < sint.Z s := by
  have : sint.Z s ≠ 0 := fun h' => h (by word)
  omega

/-- The same, as a natural number. -/
theorem Sample.len_pos_nat (s : w64) (h : ¬ s = W64 0) (h0 : 0 ≤ sint.Z s) : 0 < sint.nat s := by
  have := Sample.len_pos s h h0
  word

/-- A read update transfers between KV names of the same cluster. -/
theorem kvReadAu_same (γk γk' : KVNames) (hs : kvSame γk' γk) (Q : KVState → IProp GF) :
    kvReadAu (GF := GF) γk Q ⊢ kvReadAu γk' Q := by
  have h : etcdKV (GF := GF) γk = etcdKV γk' := funext (etcdKV_same γk γk' hs)
  unfold kvReadAu kvAu
  rw [h]

/-- A log's model read off its fields, with its samples `ss`. -/
def LogM.ofLog (v : github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log) (ss : List w64) : LogM :=
  ⟨ss, v.Stopped', v.Get1', v.Rev1', v.HasKey', v.Value', v.Get2', v.Rev2'⟩

theorem logAt_ofLog (v : github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log) (ss : List w64) :
    v.Samples' ↦*□ ss ⊢ logAt (GF := GF) v (LogM.ofLog v ss) := by
  iintro #H
  unfold logAt LogM.ofLog
  isplitl
  · iexact H
  ipureintro
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The client's latest `Get` of `key` with no options** (through `kv.Get.spec`, `isKv` at `dup = false`), with
a read update `Q`: the answer is the key's current key-values in the state `Q` read, the reply's revision the
state's. -/
theorem wp_cliGetNR [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (wp_Get : kv.Get.spec (GF := GF) (hG := hG))
    (cl : Loc) (γk : KVNames) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (key : GoString)
    (Q : KVState → IProp GF) (hsz : opSizeOk (opGetModel key [])) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
        k8s_dist.clientKvOkNR cl γk ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ kvReadAu γk Q }}
      (App (App (App (Val (cl @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty @!!
          go!"Get")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #slice.nil))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ (m : RangeRespM) (σ : KVState), rangeRespMsg resp m ∗ □ Q σ ∗
            ⌜m.kvs = σ.kvs.filter (fun v => decide (v.key = key)) ∧
              m.hdr.revision = W64 (σ.rev : Int) ∧ kvRevFits σ.rev⌝) ∨
          ⌜err ≠ GoInterface.nil⌝) }} := by
  iintro %Φ ⟨#Pc, Hlt, #Hko, #Hctx, #Hce, #Hau⟩ HΦ
  iunfold k8s_dist.clientKvOkNR at Hko
  icases Hko with ⟨%api, #Hkvf, #Hkv⟩
  ihave #Hnil : optsAt (GF := GF) slice.nil [] $$ []
  · iunfold optsAt
    iexists ([] : List GoFunc)
    isplitl
    · iapply ownSlice_nil
    isplitl
    · ipureintro; rfl
    imodintro
    iintro %i %f %g %Hf %Hg
    simp at Hf
  ihave #Hopts := optsAt_res slice.nil [] iprop(True) $$ Hnil
  rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Get_unfold.method_unfold]
  wp_pures
  wp_auto
  wp_apply (wp_Get api γk false ci cd key slice.nil [] iprop(True) Q) $$ [Hlt]
    as %resp %err ⟨Hlt, -, Hout⟩
  · (try iframe Hlt)
    iframe #
    isplitl []
    · itrivial
    isplitl []
    · rw [show (opGetModel key []).base.sortSet = false from rfl]
      iapply sortNamesIf_false
    isplitl []
    · ipureintro
      first
        | rfl
        | (refine ⟨?_, rfl⟩; unfold opGetPanics opFold OpFull.newOp; simp)
    isplitl []
    · imodintro
      iright
      isplitl []
      · ipureintro; rfl
      iunfold kvReadAu at Hau
      iunfold kvAu at Hau
      iexact Hau
    ipureintro; exact hsz
  iapply HΦ
  iframe Hlt
  icases Hout with (⟨%Herr, %m, %σ, #Hm, #HQ, %Hs⟩ | ⟨%Herr, -⟩)
  · ileft
    isplitl []
    · ipureintro; exact Herr
    iexists m, σ
    iframe Hm
    isplitl []
    · iexact HQ
    ipureintro
    obtain ⟨-, hsel, -, hrev, hb, -⟩ := Hs
    have hsel' : txn.srvRangeOk (client.getKeyOp key) σ.kvs m.kvs m.more := by
      have hr : σ.readRev (W64 0) = σ.rev := by simp [KVState.readRev]
      rw [hr, KVState.at_rev] at hsel
      exact hsel
    exact ⟨(client.srvRangeOk_getKey key _ _ _ hsel').1, hrev, hb⟩
  · iright
    ipureintro; exact Herr.1

theorem Sample.wp_proof
    (wp_CompactRevision : k8s.compactor.CompactRevision.spec (GF := GF) (hG := hG))
    (wp_Stop : k8s.compactor.Stop.spec (GF := GF) (hG := hG))
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_Get : kv.Get.spec (GF := GF) (hG := hG)) :
    Sample.spec (GF := GF) (hG := hG) := by
  intro _ cl γr γk γkS γ c cl' γc hs
  wp_start as ⟨Hlt, #Hko, #Hsh, #Hkvi, #Hc, #H0⟩
  rw [show github_com.mit_pdos.etcd_grove.examples.k8s.compactor.compactRevKey = #k8s.compactRevKey
    from rfl]
  ihave #Pe3 : isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3 $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  wp_auto
  (try wp_auto)
  ihave IH : (∃ (n : w64) (sl : GoSlice) (ss : List w64) (last : w64), "i" ∷ i_ptr ↦ n ∗
      "l" ∷ l_ptr ↦ ({ (zero_val github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log) with Samples' := sl }) ∗
      "Hss" ∷ sl ↦* ss ∗ "Hcap" ∷ ownSliceCap w64 sl (DFrac.own 1) ∗
      "#Hl" ∷ compactRevLb γc last ∗
      "%Hm" ∷ ⌜MonoFrom 0 ss last ∧ 0 ≤ sint.Z last ∧ (ss.length : Int) = sint.Z n ∧ sint.Z n ≤ 10⌝ : IProp GF)
      $$ [i l]
  · iexists _, slice.nil, [], (W64 0)
    iframe i
    simp only [named]
    isplitl [l]
    · iExactEq l; rfl
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    isplitl []
    · iExactEq H0; rfl
    ipureintro; simp [MonoFrom]
  wp_for IH
  wp_if_destruct
  · wp_apply time.wp_Sleep
    (try iintro -)
    (try wp_auto)
    wp_apply (wp_CompactRevision c cl' γkS (fun _ => iprop(True)) γc last) $$ [] as %r ⟨#Hrr, #Hlr, %Hle⟩
    · iframe #
    ihave %hr0 : ⌜0 ≤ sint.Z r⌝ $$ [Hrr]
    · iunfold recRevOk at Hrr
      icases Hrr with (%H | ⟨%H, -, -⟩)
      · subst H; ipureintro; simp
      · ipureintro; omega
    wp_apply wp_slice_literal (V := w64) [r]
    isplitr
    · ipureintro; rfl
    iintro %lit ⟨Hlit, -⟩
    wp_apply wp_slice_append sl _ _ _ _ $$ [$Hss $Hcap $Hlit] as %sl1 ⟨Hss, Hcap, -⟩
    (try wp_auto)
    wp_for_post
    iframe
    iexists _, sl1, ss ++ [r], r
    iframe
    iframe #
    ipureintro
    obtain ⟨hm1, -, hn1, hn2⟩ := Hm
    refine ⟨MonoFrom.snoc (hm1.mono (by omega)) (Int.le_refl _), hr0, ?_⟩
    have h10 : sint.Z (W64 10) = 10 := by decide
    have hn : sint.Z (n + W64 1) = sint.Z n + 1 := by word
    simp only [List.length_append, List.length_singleton]; push_cast; omega
  · imod ownSlice_persist sl _ ss $$ Hss with #Hss
    (try wp_auto)
    wp_apply (wp_Stop c cl' γkS (fun _ => iprop(True)) γc) $$ [$Hlt] as Hlt
    · iframe #
    (try iintro -)
    (try wp_auto)
    wp_apply (wp_CompactRevision c cl' γkS (fun _ => iprop(True)) γc last) $$ [] as %r ⟨#Hrr, #Hlr, %Hle⟩
    · iframe #
    ihave %hr0 : ⌜0 ≤ sint.Z r⌝ $$ [Hrr]
    · iunfold recRevOk at Hrr
      icases Hrr with (%H | ⟨%H, -, -⟩)
      · subst H; ipureintro; simp
      · ipureintro; omega
    have hmono : MonoFrom 0 ss r := Hm.1.mono (by omega)
    have hlen : ss.length = 10 := by
      obtain ⟨-, -, hn1, hn2⟩ := Hm
      have h10 : sint.Z (W64 10) = 10 := by decide
      omega
    (try wp_auto)
    -- `r`'s reached bound, below a lower bound of the history
    ihave #Hrok : k8s.revOk γkS r $$ [Hrr]
    · iunfold recRevOk at Hrr
      iunfold k8s.revOk
      icases Hrr with (%H | ⟨%H, -, #Hlb⟩)
      · ileft; ipureintro; exact H
      · iright; iframe Hlb; ipureintro; exact H
    imod (k8s_dist.revOk_lbD γr γkS γ r) $$ Hsh Hkvi Hrok with ⟨%lh, #Hlh, %Hlhb⟩
    ihave #Hau := k8s_dist.readAu_checkD γkS γ (sint.Z r).toNat lh (by omega) $$ [Hsh Hlh]
    · iframe #
    ihave #Hau' := kvReadAu_same γkS γk hs _ $$ Hau
    wp_apply wp_Background
    (try iintro -)
    (try wp_auto)
    wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny EtcdGrove.rpctypesEtcdError_asTarget _) $$ []
      as %ctx %cd %cancel ⟨#Hcancel, #Hctx, #Hce, -⟩
    (try wp_auto)
    wp_apply (wp_cliGetNR wp_Get cl γk ctx cd k8s.compactRevKey (checkQ γkS (sint.Z r).toNat)
        (opSizeOk_opGetModel (K := 15) (E := 0) (V := 0) (optsKeep_nil _ _ _) (by decide)
          (by decide))) $$ [$Hlt] as %resp %err ⟨Hlt, Hout⟩
    · iframe #
    (try wp_auto)
    wp_apply Hcancel
    (try iintro -)
    icases Hout with (⟨%Herr, %m, %σ, #Hm, #HQ, %Hσ⟩ | %Herr)
    rotate_left
    · cases err with
      | nil => exact absurd rfl Herr
      | ok ei => ?_
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iexists (LogM.ofLog _ ss)
      isplitl
      · iapply logAt_ofLog; iexact Hss
      ipureintro
      exact ⟨⟨hmono, by simp [LogM.ofLog], by simp [LogM.ofLog]⟩, hlen, by simp [LogM.ofLog]⟩
    subst Herr
    obtain ⟨hkvs, hrev, hb⟩ := Hσ
    iunfold rangeRespMsg at Hm
    icases Hm with ⟨%Hnn, %h, %ksl, %ps, #Hh, #Hhf, #Hkvf, #Hksl, #Hkvs, #Hmore, #Hcount⟩
    iunfold hdrFull at Hhf
    icases Hhf with ⟨%Hhn, -, -, #Hrevf, -, -⟩
    iunfold checkQ at HQ
    icases HQ with ⟨%Hrσ, HK⟩
    have hhdr : sint.Z m.hdr.revision = (σ.rev : Int) := by
      have := hb.lt
      rw [hrev]; word
    have hrev1 : sint.Z r ≤ sint.Z m.hdr.revision := by omega
    (try wp_auto)
    iunfold txn.kvsIs at Hkvs
    icases Hkvs with ⟨%Hlen, #Hall⟩
    ihave %Hsll := ownSlice_len _ _ _ $$ Hksl
    wp_if_destruct
    · (try wp_auto)
      iapply HΦ
      iframe Hlt
      iexists (LogM.ofLog _ ss)
      isplitl
      · iapply logAt_ofLog; iexact Hss
      ipureintro
      exact ⟨⟨hmono, by simp [LogM.ofLog]; exact hrev1, by simp [LogM.ofLog]⟩, hlen, by simp [LogM.ofLog]⟩
    obtain ⟨p0, Hp0⟩ : ∃ p0, ps[0]? = some p0 := by
      have : 0 < ps.length := by
        rw [Hsll.1]; exact Sample.len_pos_nat ksl.len Hif Hsll.2
      exact ⟨ps[0], List.getElem?_eq_getElem this⟩
    obtain ⟨kv0, Hkv0⟩ : ∃ kv0, m.kvs[0]? = some kv0 := by
      have : 0 < m.kvs.length := by
        rw [← Hlen]; exact List.length_pos_of_mem (List.mem_of_getElem? Hp0)
      exact ⟨m.kvs[0], List.getElem?_eq_getElem this⟩
    ihave #Hkv := Hall $$ %0 %p0 %kv0 %Hp0 %Hkv0
    iunfold txn.kvIs at Hkv
    icases Hkv with ⟨%kSl, %vSl, -, -, -, #HmF, #HvF, #HvalF, #HvS, -⟩
    have Hbnd0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z ksl.len := by
      have h3 := Sample.len_pos ksl.len Hif Hsll.2
      have h4 : sint.Z (W64 0) = 0 := by decide
      omega
    simp only [Hbnd0, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index _ (sint.Z (W64 0)) _ DFrac.discard p0 Hbnd0.1 $$ [Hksl] as -
    · iframe Hksl; ipureintro; exact Hp0
    (try wp_auto)
    wp_apply wp_bytes_to_string vSl kv0.value DFrac.discard $$ [HvS] as -
    · iexact HvS
    -- the key's value: `FormatInt c` for a `c` that is `0` or reached
    have hkv : keyValue σ k8s.compactRevKey = some kv0.value := by
      unfold keyValue; rw [← hkvs]
      cases hm : m.kvs with
      | nil => simp [hm] at Hkv0
      | cons a l => simp only [hm, List.getElem?_cons_zero, Option.some.injEq] at Hkv0; subst Hkv0; rfl
    icases HK with (%Hn | ⟨%c, %Hc, #Hrc⟩)
    · rw [hkv] at Hn; cases Hn
    rw [hkv] at Hc
    have hval : kv0.value = fmtInt c (W64 10) := Option.some.inj Hc
    rw [hval]
    (try wp_auto)
    -- the second `Get`: `c`'s reached bound, below a lower bound of the history, before it
    imod (k8s_dist.revOk_lbD γr γkS γ c) $$ Hsh Hkvi Hrc with ⟨%lh2, #Hlh2, %Hlhb2⟩
    ihave #Hau2 := k8s_dist.readAu_checkD γkS γ (sint.Z c).toNat lh2 (by omega) $$ [Hsh Hlh2]
    · iframe #
    ihave #Hau2' := kvReadAu_same γkS γk hs _ $$ Hau2
    ihave %hc0 : ⌜0 ≤ sint.Z c⌝ $$ [Hrc]
    · iunfold k8s.revOk at Hrc
      icases Hrc with (%H | ⟨%H, -⟩)
      · subst H; ipureintro; simp
      · ipureintro; omega
    wp_apply wp_Background
    (try iintro -)
    (try wp_auto)
    wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny EtcdGrove.rpctypesEtcdError_asTarget _) $$ []
      as %ctx2 %cd2 %cancel2 ⟨#Hcancel2, #Hctx2, #Hce2, -⟩
    (try wp_auto)
    wp_apply (wp_cliGetNR wp_Get cl γk ctx2 cd2 k8s.compactRevKey (checkQ γkS (sint.Z c).toNat)
        (opSizeOk_opGetModel (K := 15) (E := 0) (V := 0) (optsKeep_nil _ _ _) (by decide)
          (by decide))) $$ [$Hlt] as %resp2 %err2 ⟨Hlt, Hout2⟩
    · iframe #
    (try wp_auto)
    wp_apply Hcancel2
    (try iintro -)
    icases Hout2 with (⟨%Herr2, %m2, %σ2, #Hm2, #HQ2, %Hσ2⟩ | %Herr2)
    rotate_left
    · cases err2 with
      | nil => exact absurd rfl Herr2
      | ok ei => ?_
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iexists (LogM.ofLog _ ss)
      isplitl
      · iapply logAt_ofLog; iexact Hss
      ipureintro
      exact ⟨⟨hmono, by simp [LogM.ofLog]; exact hrev1, by simp [LogM.ofLog]; exact ⟨c, rfl⟩⟩, hlen,
        by simp [LogM.ofLog]⟩
    subst Herr2
    obtain ⟨-, hrev2, hb2⟩ := Hσ2
    iunfold rangeRespMsg at Hm2
    icases Hm2 with ⟨%Hnn2, %h2, %sl2, %ps2, #Hh2, #Hhf2, -, -, -, -, -⟩
    iunfold hdrFull at Hhf2
    icases Hhf2 with ⟨%Hhn2, -, -, #Hrevf2, -, -⟩
    iunfold checkQ at HQ2
    icases HQ2 with ⟨%Hcσ, -⟩
    have hhdr2 : sint.Z m2.hdr.revision = (σ2.rev : Int) := by
      have := hb2.lt
      rw [hrev2]; word
    have hrev2' : sint.Z c ≤ sint.Z m2.hdr.revision := by omega
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iexists (LogM.ofLog _ ss)
    isplitl
    · iapply logAt_ofLog; iexact Hss
    ipureintro
    exact ⟨⟨hmono, by simp [LogM.ofLog]; exact hrev1, by simp [LogM.ofLog]; exact ⟨c, rfl, hrev2'⟩⟩, hlen,
      by simp [LogM.ofLog]⟩

end proof

end k8s_compactor
end EtcdGrove
end Perennial
