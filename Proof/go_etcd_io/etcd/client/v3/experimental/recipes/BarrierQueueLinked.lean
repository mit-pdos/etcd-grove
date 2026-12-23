/- Barrier uses only Get, the guarded create with no lease, Delete and the
watch of this key. Wait starts watching at the Get revision plus one. -/
module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.Link
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueWaitKeyEvents
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueWaitEvents
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueuePutNewKV
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.NewKVQueue

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.experimental.recipes go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics] [EM : EtcdModel GF]
variable [go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions]

def barrierClient (c : Loc) (key : GoString) : IProp GF :=
  iprop(∃ kv : GoInterfaceOk, clientKVAddr c ↦□ GoInterface.ok kv ∗
    isEtcdKVTodo kv key ∗ queueTxn kv key (W64 0) ∗ isEtcdDeleteKVTodo kv key ∗
    queueWatchClient c key)

instance barrierClient_persistent (c : Loc) (key : GoString) :
    Persistent (barrierClient (GF := GF) c key) := by
  unfold barrierClient; infer_instance

def isBarrierQueue (b c : Loc) (key : GoString) : IProp GF :=
  iprop(structFieldRef Barrier go!"client" b ↦□ c ∗
    structFieldRef Barrier go!"ctx" b ↦□ GoInterface.ok todoCtxVal ∗
    structFieldRef Barrier go!"key" b ↦□ key ∗ barrierClient c key ∗
    ⌜key.length ≤ 2 ^ 27⌝)

instance isBarrierQueue_persistent (b c : Loc) (key : GoString) :
    Persistent (isBarrierQueue (GF := GF) b c key) := by
  unfold isBarrierQueue; infer_instance

theorem wp_WaitEvents_queue [HasExt reflectExt] :
    WaitEvents.specQueue (GF := GF) (hG := hG) :=
  WaitEvents.wp_proofQueue v3.wp_WithRev (waitEvents.wp_proofQueue v3.WatchResponse.wp_Err)

private theorem wp_newKV_queue :
    newKV.specQueue (GF := GF) (hG := hG) :=
  newKV.wp_proofQueue (putNewKV.wp_proofQueue v3.wp_Version v3.wp_Compare v3.wp_WithLease
    v3.wp_OpPut context.wp_TODO)

theorem newKey.wp_proofQueue
    (kv : GoInterfaceOk) (pfx key : GoString) (lease lo : w64) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      levelTok 0 ∗ (queueTxn kv pfx lease ∗ etcdReached lo ∗ ⌜pfx <+: key ∧ key.length ≤ recipesStrMax⌝) }}
    (App (App (App (Val (@! go_etcd_io.etcd.client.v3.experimental.recipes.newKey))
      (Val #(GoInterface.ok kv))) (Val #key)) (Val #lease))
  {{ (rk : Loc) (err : GoInterface), RET (PairV #rk #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ r : w64, ownRemoteKV rk ⟨GoInterface.ok kv, key, r, []⟩ ∗
        etcdReached r ∗ keyCreatedAt pfx key [] lease r ∗
        ⌜sint.Z lo ≤ sint.Z r ∧ sint.Z r < 2 ^ 63 - 1⌝) ∨
      (concurrency.isPkgErr ErrKeyExists err ∗ ⌜rk = null⌝ ∗ ∃ r : w64, etcdReached r ∗
        etcdPresent pfx key r ∗ ⌜sint.Z lo ≤ sint.Z r⌝) ∨
      ⌜err ≠ GoInterface.nil ∧ rk = null⌝) }} := by
  wp_start as ⟨Hlt, #Hkv, #Hlo, %Hk⟩
  wp_auto
  wp_apply wp_newKV_queue kv pfx key [] lease lo $$ [$Hlt $Hpkg $Hkv $Hlo] as %rk %err ⟨Hlt, Hres⟩
  · ipureintro; exact ⟨Hk.1, Hk.2, by simp⟩
  (try wp_auto)
  iapply HΦ
  iframe Hlt
  icases Hres with (H | H | ⟨%Hne, -⟩)
  · ileft; iexact H
  · iright; ileft; iexact H
  · iright; iright; ipureintro; exact Hne

theorem NewBarrier.wp_proofQueue
    (client : Loc) (key : GoString) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      barrierClient client key ∗ ⌜key.length ≤ recipesPfxMax⌝ }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.experimental.recipes.NewBarrier)) (Val #client))
      (Val #key))
  {{ (b : Loc), RET #b; isBarrierQueue b client key }} := by
  wp_start as ⟨#Hc, %Hkl⟩
  iapply wp_fupd
  wp_auto
  wp_apply context.wp_TODO
  (try wp_auto)
  irename «$r0» => Hb
  generalize «$r0_ptr» = b at *
  iStructNamed Hb
  ipersist client
  ipersist ctx
  ipersist key
  imodintro
  iapply HΦ
  unfold isBarrierQueue
  iframe #
  ipureintro; exact Hkl

theorem Barrier.Hold.wp_proofQueue
    (b client : Loc) (key : GoString) (lo : w64) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      levelTok 0 ∗ (isBarrierQueue b client key ∗ etcdReached lo) }}
    (App (Val (b @!! go.GoType.PointerType Barrier.ty @!! go!"Hold")) (Val #()))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ r : w64, etcdReached r ∗ keyCreatedAt key key [] (W64 0) r ∗
        ⌜sint.Z lo ≤ sint.Z r⌝) ∨
      (concurrency.isPkgErr ErrKeyExists err ∗ ∃ r : w64, etcdReached r ∗ etcdPresent key key r ∗
        ⌜sint.Z lo ≤ sint.Z r⌝) ∨
      ⌜err ≠ GoInterface.nil⌝) }} := by
  wp_start as ⟨Hlt, #Hb, #Hlo⟩
  iunfold isBarrierQueue at Hb
  icases Hb with ⟨#Hbc, -, #Hbk, #Hcl, %Hkl⟩
  iunfold barrierClient at Hcl
  icases Hcl with ⟨%kv, #Hkvf, -, #Hkv, -⟩
  wp_auto
  wp_apply newKey.wp_proofQueue kv key key (W64 0) lo $$ [$Hlt $Hpkg $Hkv $Hlo] as %rk %err ⟨Hlt, Hres⟩
  · ipureintro; exact ⟨List.prefix_refl key, by word⟩
  icases Hres with (⟨%Heq, %r, -, #Hr, #Hc, %Hrr⟩ | ⟨#Herr, %Hrk, %r, #Hr, #Hp, %Hlr⟩ | %Hne)
  · subst Heq
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    ileft
    isplitr
    · ipureintro; rfl
    iexists r
    iframe Hr Hc
    ipureintro; exact Hrr.1
  · (try wp_auto)
    iapply HΦ
    iframe Hlt
    iright; ileft
    iframe Herr
    iexists r
    iframe Hr Hp
    ipureintro; exact Hlr
  · (try wp_auto)
    iapply HΦ
    iframe Hlt
    iright; iright
    ipureintro; exact Hne.1

theorem Barrier.Release.wp_proofQueue
    (b client : Loc) (key : GoString) (lo : w64) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      levelTok 0 ∗ (isBarrierQueue b client key ∗ etcdReached lo) }}
    (App (Val (b @!! go.GoType.PointerType Barrier.ty @!! go!"Release")) (Val #()))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ r : w64, etcdReached r ∗ etcdAbsent key key r ∗
        ⌜sint.Z lo ≤ sint.Z r⌝) ∨
      ⌜err ≠ GoInterface.nil⌝) }} := by
  wp_start as ⟨Hlt, #Hb, #Hlo⟩
  iunfold isBarrierQueue at Hb
  icases Hb with ⟨#Hbc, #Hbx, #Hbk, #Hcl, %Hkl⟩
  iunfold barrierClient at Hcl
  icases Hcl with ⟨%kv, #Hkvf, -, -, #HDel, -⟩
  wp_auto
  ihave #Hnil := optsAt_nil (GF := GF)
  iunfold isEtcdDeleteKVTodo at HDel
  obtain ⟨hkk, hke⟩ := concurrency.deleteOp_fields key
  wp_apply HDel $$ %key %slice.nil %([] : List (OpFull → OpFull)) %lo [$Hlt $Hnil $Hlo] as %resp %err ⟨Hlt, #Hres⟩
  · (try iframe Hlt)
    ipureintro
    refine ⟨concurrency.deleteOp_not_panics key, ?_, by rw [hke]; simp, rfl, deleteOp_size (by omega)⟩
    rw [hkk, hke]; exact concurrency.keyRangeUnder_key key key (List.prefix_refl key)
  iunfold deleteResult at Hres
  icases Hres with (%Hne | ⟨%Heq, %r, %s, #Hr, %Hrr, #Hts⟩)
  · (try wp_auto)
    iapply HΦ
    iframe Hlt
    iright
    ipureintro; exact Hne
  · subst Heq
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    ileft
    isplitr
    · ipureintro; rfl
    iexists r
    iframe Hr
    isplitl
    · iapply concurrency.deleteTxn_absent $$ Hts
    ipureintro; exact Hrr.1

open _root_.Perennial.EtcdGrove.concurrency in
theorem Barrier.Wait.wp_proofQueue [HasExt reflectExt]
    (b client : Loc) (key : GoString) (lo : w64) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      levelTok 0 ∗ (isBarrierQueue b client key ∗ etcdReached lo ∗ ⌜0 ≤ sint.Z lo⌝) }}
    (App (Val (b @!! go.GoType.PointerType Barrier.ty @!! go!"Wait")) (Val #()))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ r : w64, etcdReached r ∗ etcdAbsent key key r ∗
        ⌜sint.Z lo ≤ sint.Z r⌝) ∨
      ⌜err ≠ GoInterface.nil⌝) }} := by
  wp_start as ⟨Hlt, #Hb, #Hlo, %Hlo0⟩
  ihave #Hcc : _root_.Perennial.context.isClosedchanInit (GF := GF) $$ []
  · iapply _root_.Perennial.context.isClosedchanInit_of_init
    iPkgInit
  iunfold isBarrierQueue at Hb
  icases Hb with ⟨#Hbc, #Hbx, #Hbk, #Hcl, %Hkl⟩
  iunfold barrierClient at Hcl
  icases Hcl with ⟨%kv, #Hkvf, #HGet, -, -, #HW⟩
  wp_auto
  ihave #Hnil := optsAt_nil (GF := GF)
  ihave #Hopts := optsAt_res slice.nil [] iprop(True) $$ Hnil
  iunfold isEtcdKVTodo at HGet
  ihave #HG := HGet $$ %key %slice.nil %([] : List (OpFull → OpFull)) %iprop(True) %lo
  wp_apply HG $$ [Hlt] as %gresp %gerr ⟨Hlt, -, #Hgres, -⟩
  · (try iframe Hlt)
    iframe Hopts Hlo
    ipureintro
    exact ⟨keyOp_not_panics, (keyOp_t key).1, by
      simp [OpFull.getExact, op_simps] <;> (try split) <;> (try simp) <;> (try decide) <;> (try word), (by simp [op_simps] <;> (try split) <;> (try simp) <;> (try decide)),
      getOp_size (by omega)⟩
  iunfold kvGetResultR at Hgres
  icases Hgres with (%Hgne | ⟨%Hgnil, %R, #HgRev, #HRR, %HRle, Hgr⟩)
  · obtain ⟨e, rfl⟩ : ∃ e, gerr = GoInterface.ok e := by
      cases gerr with
      | nil => exact absurd rfl Hgne
      | ok e => exact ⟨e, rfl⟩
    wp_auto
    iapply HΦ
    iframe Hlt
    iright
    ipureintro; exact Hgne
  subst Hgnil
  have HkT : (opGetModel key []).t = W64 1 ∧ (opGetModel key []).key = key ∧
      (opGetModel key []).base.rangeEnd = [] ∧ (opGetModel key []).base.rev = W64 0 ∧
      (opGetModel key []).base.serializable = false := keyOp_t key
  have HRle' : sint.Z lo ≤ sint.Z R := HRle.1 HkT.2.2.2.2
  have HkP : (opGetModel key []).isPrefixGet key = false := keyOp_isPrefixGet key key
  rw [ite_eq_right (c := (opGetModel key []).isPrefixGet key = true) (by rw [HkP]; simp)]
  unfold getRespRange
  rw [ite_eq_left (show (opGetModel key []).base.rev = W64 0 ∧
      KeyRangeUnder key (opGetModel key []).key (opGetModel key []).base.rangeEnd from
    ⟨HkT.2.2.2.1, by rw [HkT.2.1, HkT.2.2.1]; exact keyRangeUnder_key key key (List.prefix_refl key)⟩)]
  icases Hgr with ⟨%s', %gsl, %gps, %gkvs, #Hs', %Hwf', #Hgsl, #Hgps, #Hgkvs, %Hgok⟩
  iunfold kvPtrsAt at Hgkvs
  icases Hgkvs with ⟨%Hgl, -⟩
  ihave %Hgslen := ownSlice_len $$ Hgps
  obtain ⟨Hkabs, Hkpres⟩ := keyOp_kvs key key s' gkvs Hwf' Hgok
  wp_auto
  wp_if_destruct
  · -- no key: released already
    iapply HΦ
    iframe Hlt
    ileft
    isplitr
    · ipureintro; rfl
    iexists R
    iframe HRR
    isplitl
    · unfold etcdAbsent
      iexists s'
      iframe Hs'
      ipureintro
      intro v hv hvk
      have h1 := Hkpres v hv hvk
      have h2 : gkvs.length = 0 := by rw [← Hgl]; word
      rw [h1] at h2; simp at h2
    ipureintro; exact HRle'
  · -- wait for the key's delete from `R + 1`
    iunfold getRespRev at HgRev
    icases HgRev with ⟨%hdr, #Hhdr, %Hhdrnn, #HhRev⟩
    wp_auto
    wp_apply wp_slice_literal (l := [evDelete])
    isplitr
    · ipureintro; rfl
    iintro %slT ⟨HslT, -⟩
    ipersist HslT
    (try wp_auto)
    wp_apply recipes.wp_WaitEvents_queue client key key (R + W64 1) _ [evDelete] evDelete $$ [$Hpkg $Hcc $HW $HslT]
      as %ev %werr Hwr
    · ipureintro
      refine ⟨rfl, List.prefix_refl key, ?_, by word⟩
      have := HRle.2; word
    icases Hwr with (⟨%Hwnil, #Hwev⟩ | %Hwne)
    rotate_left
    · obtain ⟨e, rfl⟩ : ∃ e, werr = GoInterface.ok e := by
        cases werr with
        | nil => exact absurd rfl Hwne
        | ok e => exact ⟨e, rfl⟩
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright
      ipureintro; exact Hwne
    subst Hwnil
    ihave ⟨%r, #Hr, #Habs, %Hrr⟩ := waitedEvent_key_delete key key (R + W64 1) ev $$ Hwev
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    ileft
    isplitr
    · ipureintro; rfl
    iexists r
    iframe Hr Habs
    ipureintro
    have := HRle.2; word

end Perennial.EtcdGrove.recipes
