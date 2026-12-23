/-
Lean-first (no Rocq counterpart).

The proof of `Compact`: the round's transaction (`casTxn ev rev`) built as `kubernetes`'
`OptimisticPut` builds its (`kv.Txn`, `If(Version(key) = ev)`, `Then(OpPut(key,
FormatInt(rev, 10)))`, `Else(OpGet(key))`), through the client's laws (`k8sClient`: `kvTxn`, `txnIf`/`txnThen`/`txnElse`,
`casCommit`, the reply's revision reached kept); then
- the compare failed: the else branch's get is the key's key-values (`failure_resps`), which the
  caller's `casPost` says hold `FormatInt c` for a recorded, reached `c`: `Kvs[0]` exists and
  `ParseInt` reads `c` back;
- it held: at `rev ≠ 0` the client's `Compact(rev)` (`rev` reached, the caller's `revOk`).

The client's `Compact` goes through `kv.Compact.spec`, at the client's KV handle (`clientKvOk`: its
`isKv` carries the store's receipt bound).
-/
module

public import Spec.k8s_io.apiserver.pkg.storage.etcd3.Compact
public import Spec.go_etcd_io.etcd.client.v3.Compare
public import Spec.go_etcd_io.etcd.client.v3.Version
public import Spec.go_etcd_io.etcd.client.v3.OpPut
public import Spec.go_etcd_io.etcd.client.v3.OpGet
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__GetResponseRange
public import Spec.strconv.FormatInt
public import Spec.strconv.ParseInt
public import Spec.k8s_io.klog.v2.V
public import Spec.k8s_io.klog.v2.Verbose__Infof
public import Proof.go_etcd_io.etcd.client.v3.ClientCallLaws
public import Proof.go_etcd_io.etcd.client.v3.KVMembers
public import Proof.ReceiptTactics

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open go_etcd_io.etcd.server.v3.etcdserver etcd_txnlin

/-! ## The proof -/

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : k8s_io.apiserver.pkg.storage.etcd3.Assumptions]

/-- See the file header. -/
theorem Compact.wp_proof
    (wp_Version : EtcdGrove.Version.spec (GF := GF) (hG := hG))
    (wp_Compare : EtcdGrove.Compare.spec (GF := GF) (hG := hG))
    (wp_OpPut : EtcdGrove.OpPut.spec (GF := GF) (hG := hG)) (wp_OpGet : EtcdGrove.OpGet.spec (GF := GF) (hG := hG))
    (wp_FormatInt : EtcdGrove.strconv.FormatInt.spec (GF := GF) (hG := hG))
    (wp_ParseInt : EtcdGrove.strconv.ParseInt.spec (GF := GF) (hG := hG))
    (wp_GetResponseRange : EtcdGrove.ResponseOp.GetResponseRange.spec (GF := GF) (hG := hG))
    (wp_V : EtcdGrove.klog.V.spec (GF := GF) (hG := hG))
    (wp_Infof : EtcdGrove.klog.Verbose.Infof.spec (GF := GF) (hG := hG))
    (h_client_Compact_kv : client.client_Compact_kv.law (GF := GF) (hG := hG)) :
    Compact.spec (GF := GF) (hG := hG) := by
  intro _ cl K γk ci cd Seen recorded _ _ ev rev hsame hcret
  wp_start as ⟨Hlt, #HK, #Hko, #Hctx, #Hce, #Hcas, #Hev, #Hrev⟩
  iunfold k8sClient at HK
  icases HK with ⟨%hK, #Hh⟩
  ihave #Psc : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  rw [show k8s_io.apiserver.pkg.storage.etcd3.compactRevKey = #compactRevKey from rfl]
  wp_auto
  ihave #Hnil := optsAt_nil (GF := GF)
  wp_apply wp_OpGet compactRevKey slice.nil [] $$ [] as %op2 #Hop2
  · iframe #
    ipureintro
    unfold opGetPanics opFold OpFull.newOp; simp
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl4 ⟨Hsl4, -⟩
  ipersist Hsl4
  wp_auto
  generalize hsl4 : slice.mk sl4 _ _ = esl
  ihave #Heops : opsAt esl [opGetModel compactRevKey []] $$ []
  · iunfold opsAt
    iexists _
    iframe Hsl4
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %o %m %Ho %Hm
    rcases i with _ | i
    · cases Ho; cases Hm; iexact Hop2
    · simp at Ho
  wp_apply wp_FormatInt rev (W64 10) $$ [] as %str %Hstr
  · iframe #; ipureintro; decide
  subst Hstr
  wp_apply wp_OpPut compactRevKey (fmtInt rev (W64 10)) slice.nil [] $$ [] as %op #Hop
  · iframe #
    ipureintro
    simp [opPutModel, opFold, OpFull.putPanics, OpFull.putInit, OpFull.newOp, OpModel.zero]
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl2 ⟨Hsl2, -⟩
  ipersist Hsl2
  wp_take_receipt as Hr
  (try wp_auto)
  generalize hsl2 : slice.mk sl2 _ _ = tsl
  ihave #Hops : opsAt tsl [opPutModel compactRevKey (fmtInt rev (W64 10)) []] $$ []
  · iunfold opsAt
    iexists _
    iframe Hsl2
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %o %m %Ho %Hm
    rcases i with _ | i
    · cases Ho; cases Hm; iexact Hop
    · simp at Ho
  wp_apply wp_Version compactRevKey as %c0 #Hc0
  wp_apply wp_Compare c0 _ go!"=" .eq _ (.num ev) $$ [] as %c1 #Hc1
  · iframe #
    ipureintro
    exact ⟨rfl, ⟨ev, Or.inl rfl, rfl⟩⟩
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl3 ⟨Hsl3, -⟩
  ipersist Hsl3
  wp_auto
  generalize hsl3 : slice.mk sl3 _ _ = csl
  ihave #Hcmps : cmpsAt csl [compareM (cmpKeyM .version compactRevKey) .eq (.num ev)] $$ []
  · iunfold cmpsAt
    iexists _
    iframe Hsl3
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %c %m %Hc %Hm
    rcases i with _ | i
    · cases Hc; cases Hm; iexact Hc1
    · simp at Hc
  ihave #Hkf := hK.kvField cl $$ Hh
  icases Hkf with ⟨%api, #Hkvf, #Hkv⟩
  wp_auto
  wp_apply (hK.kvTxn cl api ci cd) as %t ⟨%tp, %Ht, Hobj⟩
  · iframe #
  subst Ht
  (try wp_auto)
  wp_apply (hK.txnIf tp ci cd TxnBuild.empty csl
      [compareM (cmpKeyM .version compactRevKey) .eq (.num ev)]) $$ [Hobj] as Hobj
  · iframe #
    iframe Hobj
    ipureintro; simp [TxnBuild.empty]
  (try wp_auto)
  wp_apply (hK.txnThen tp ci cd _ tsl
      [opPutModel compactRevKey (fmtInt rev (W64 10)) []]
      [.put compactRevKey (fmtInt rev (W64 10)) (W64 0)]) $$ [Hobj] as Hobj
  · iframe #
    iframe Hobj
    ipureintro; exact ⟨rfl, rfl, rfl⟩
  (try wp_auto)
  wp_apply (hK.txnElse tp ci cd _ esl
      [opGetModel compactRevKey []] [.get (opGetModel compactRevKey [])]) $$ [Hobj] as Hobj
  · iframe #
    iframe Hobj
    ipureintro; exact ⟨rfl, rfl⟩
  (try wp_auto)
  ihave Hobj : K.txnAt tp ci cd ⟨casClientTxn ev rev, true, true, true⟩ $$ [Hobj]
  · iExactEq Hobj
    simp [TxnModel.empty, clientTxn, linkv.cmpOf, compareM, cmpKeyM, clientTOp]
  ihave #Hcas' := Hcas
  iunfold casOk at Hcas'
  ihave Hau := Hcas' $$ %ev %rev Hev Hrev Hr
  wp_apply (hK.casCommit tp γk hsame ci cd ⟨casClientTxn ev rev, true, true, true⟩ ev rev
      (casPost γk Seen recorded ev rev) rfl) $$ [$Hlt Hobj Hau]
    as %resp %err ⟨Hlt, Hout⟩
  · iframe #
    iframe
  icases Hout with (⟨%Herr, %m, %σ, #Hm, HQ, %Hσ, #Hrvl⟩ | ⟨%Herr, #Hke⟩)
  rotate_left
  · -- the transaction failed: no revision
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    wp_auto
    iapply HΦ
    iframe Hlt
    iframe #
    isplitr
    · unfold recRevOk; ileft; ipureintro; rfl
    isplitr
    · ipureintro; intro _; rfl
    iunfold kvErr at Hke
    icases Hke with ⟨-, #Hse, -⟩
    iapply fmtArgOk_of_statusErrOk $$ Hse
  subst Herr
  obtain ⟨hok, hrel, hpos⟩ := Hσ
  iunfold txnRespMsg at Hm
  icases Hm with ⟨%Hnn, %h, %rsl, %ps, #Hh, #Hhf, #Hsucc, #Hrs, #Hrsl, #Hms⟩
  iunfold hdrFull at Hhf
  icases Hhf with ⟨%Hhn, -, -, #Hrevf, -, -⟩
  iunfold casPost at HQ
  icases HQ with ⟨#HSeen, HQ⟩
  ihave #Hcr : revOk γk m.hdr.revision $$ []
  · unfold revOk
    by_cases h0 : m.hdr.revision = W64 0
    · ileft; ipureintro; exact h0
    iright
    isplitr
    · ipureintro
      have h1 : sint.Z m.hdr.revision ≠ 0 := fun h => h0 (by word)
      omega
    iunfold kvRevLb at Hrvl; iexact Hrvl
  wp_auto
  cases hs : m.succeeded
  · -- the compare failed: the key's value
    rw [hs] at hok hrel
    rw [← hok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases HQ with ⟨%c, %Hkv, #Hrc, #Hoc⟩
    have hok' : (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (casTxn ev rev)).1 = false := by
      unfold casWins at hok; exact hok.symm
    obtain ⟨rv, more, count, hresps⟩ := kubernetes.failure_resps σ.kvs
      (W64 ((σ.rev + 1 : Nat) : Int)) [.ver compactRevKey ev]
      [.put compactRevKey (fmtInt rev (W64 10))] compactRevKey m.resps hok' hrel
    -- the key's key-values: the first holds `FormatInt c`
    obtain ⟨v0, rest, hF, hv0⟩ : ∃ v0 rest, σ.kvs.filter (fun v => decide (v.key = compactRevKey)) =
        v0 :: rest ∧ v0.value = fmtInt c (W64 10) := by
      unfold keyValue at Hkv
      revert Hkv
      cases σ.kvs.filter (fun v => decide (v.key = compactRevKey)) with
      | nil => intro h; simp at h
      | cons v0 rest => intro h; simp at h; exact ⟨v0, rest, rfl, h⟩
    rw [hF] at hresps
    ihave ⟨%Hpl, #Hmall⟩ := opRespsMsg_at ps m.resps $$ Hms
    rw [hresps] at Hpl
    obtain ⟨p0, rfl⟩ : ∃ p0, ps = [p0] := by
      match ps, Hpl with
      | [p0], _ => exact ⟨p0, rfl⟩
    ihave #Hp0 := Hmall $$ %0 %p0 %(OpRespM.range rv (v0 :: rest) more count) %rfl
      %(by rw [hresps]; rfl)
    simp only [opRespMsg]
    icases Hp0 with ⟨%Hp0nn, %w, %rr, #Hw0, #Hrr0, #Hrange⟩
    iunfold txn.rangeResponseIs at Hrange
    icases Hrange with ⟨%Hrrnn, %h2, %ksl, %kps, #Hh2, %Hh2nn, #Hrev2, #Hkvsf, #Hksl, #Hkvsis, #Hmore,
      #Hcount⟩
    iunfold txn.kvsIs at Hkvsis
    icases Hkvsis with ⟨%Hklen, #Hkall⟩
    obtain ⟨kp0, kps', rfl⟩ : ∃ kp0 kps', kps = kp0 :: kps' := by
      cases kps with
      | nil => simp at Hklen
      | cons kp0 kps' => exact ⟨kp0, kps', rfl⟩
    ihave #Hk0 := Hkall $$ %0 %kp0 %v0 %rfl %rfl
    iunfold txn.kvIs at Hk0
    icases Hk0 with ⟨%keySl, %valSl, #Hkey, #Hkeys, #Hcrt, #Hmod, #Hver, #Hval, #Hvals, #Hlease⟩
    ihave %Hrsll := ownSlice_len _ _ _ $$ Hrsl
    ihave %Hksll := ownSlice_len _ _ _ $$ Hksl
    ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
    · iPkgInit
    wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z rsl.len by
      simp at Hrsll; constructor <;> word))]
    wp_apply wp_load_slice_index rsl (sint.Z (W64 0)) [p0] _ p0 (by decide) $$ [Hrsl] as -
    · iframe Hrsl; ipureintro; rfl
    wp_apply wp_GetResponseRange p0 w rr $$ [$Ppb $Hw0 $Hrr0]
    · ipureintro; exact Hp0nn
    (try wp_auto)
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z ksl.len by
      simp at Hksll; constructor <;> word))]
    wp_apply wp_load_slice_index ksl (sint.Z (W64 0)) (kp0 :: kps') _ kp0 (by decide) $$ [Hksl] as -
    · iframe Hksl; ipureintro; rfl
    (try wp_auto)
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z rsl.len by
      simp at Hrsll; constructor <;> word))]
    wp_apply wp_load_slice_index rsl (sint.Z (W64 0)) [p0] _ p0 (by decide) $$ [Hrsl] as -
    · iframe Hrsl; ipureintro; rfl
    wp_apply wp_GetResponseRange p0 w rr $$ [$Ppb $Hw0 $Hrr0]
    · ipureintro; exact Hp0nn
    (try wp_auto)
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z ksl.len by
      simp at Hksll; constructor <;> word))]
    wp_apply wp_load_slice_index ksl (sint.Z (W64 0)) (kp0 :: kps') _ kp0 (by decide) $$ [Hksl] as -
    · iframe Hksl; ipureintro; rfl
    (try wp_auto)
    wp_apply wp_bytes_to_string valSl v0.value DFrac.discard $$ [Hvals] as -
    · iexact Hvals
    ihave #Pstrconv : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
    · iPkgInit
    wp_apply wp_ParseInt v0.value (W64 10) (W64 64) (by word) (by word) (by word) (by word) as %n %perr %Hp
    obtain ⟨rfl, rfl⟩ := Hp c hv0 rfl rfl
    wp_auto
    iapply HΦ
    iframe Hlt
    iframe #
    isplitr
    · unfold recRevOk
      iunfold revOk at Hoc
      icases Hoc with (%Hc0 | ⟨%Hcpos, #Hclb⟩)
      · ileft; ipureintro; exact Hc0
      · iright; iframe #; ipureintro; exact Hcpos
    isplitr
    · ipureintro; intro h; exact absurd rfl h
    unfold fmt.argOk; itrivial
  · -- the compare held: the put, then the compaction
    rw [hs] at hok
    rw [← hok]
    simp only [↓reduceIte]
    wp_auto
    wp_if_destruct
    · -- `rev = 0`: the first round, no compaction
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iframe #
      isplitr
      · unfold recRevOk; ileft; ipureintro; rfl
      isplitr
      · ipureintro; intro _; rfl
      unfold fmt.argOk; itrivial
    -- the client's `Compact(rev)`, `rev` reached
    ihave #Hrev' := Hrev
    iunfold revOk at Hrev'
    icases Hrev' with (%Hr0 | ⟨%Hrpos, #Hrlb⟩)
    · exact absurd Hr0 Hif
    ihave #Hko' := Hko
    iunfold clientKvOk at Hko'
    icases Hko' with ⟨%api', %dup, #Hkvf', #HkvOk⟩
    ihave %Hapi : ⌜api = api'⌝ $$ []
    · icombine Hkvf Hkvf' gives %Heq
      ipureintro; exact go.intoVal_inj (by simpa [client.kvIfaceOf] using Heq)
    subst Hapi
    wp_apply (h_client_Compact_kv api γk dup ci cd rev (by word)) $$ [$Hlt]
      as %cresp %cerr ⟨Hlt, Hcout⟩
    · iframe #
      rw [hcret]
      iExactEq Hrlb
      simp
    icases Hcout with (⟨%Hce0, %cm, -⟩ | ⟨%Hce0, #Hcke⟩)
    · subst Hce0
      (try wp_auto)
      ihave #Pkl : isPkgInit (PROP := IProp GF) pkg_id.k8s_io.klog.v2 $$ []
      · iPkgInit
      wp_apply (hK.endpoints cl) $$ [$Hlt] as %esl ⟨Hlt, Hesl⟩
      · iframe #
      (try wp_auto)
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl5 ⟨Hsl5, -⟩
      wp_auto
      wp_apply wp_V (W32 4) as %vb -
      wp_apply wp_Infof vb _ _ _ _ $$ [$Hsl5 Hesl] as -
      · iframe #
        klog_args_intro
        isplitl []
        · iapply klog.argOkAt_int64
        isplitl [Hesl]
        · iapply klog.argOkAt_strSlice $$ Hesl
        itrivial
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iframe #
      isplitl [HQ]
      · unfold recRevOk; iright
        isplitr
        · ipureintro; exact Hrpos
        iframe
        iframe #
      isplitr
      · ipureintro; intro h; exact absurd rfl h
      unfold fmt.argOk; itrivial
    · cases cerr with
      | nil => exact absurd rfl Hce0.1
      | ok ei => ?_
      wp_auto
      iapply HΦ
      iframe Hlt
      iframe #
      isplitr
      · unfold recRevOk; ileft; ipureintro; rfl
      isplitr
      · ipureintro; intro _; rfl
      iunfold kvErr at Hcke
      icases Hcke with ⟨-, #Hse, -⟩
      iapply fmtArgOk_of_statusErrOk $$ Hse

end proof

end k8s
end EtcdGrove
end Perennial
