/-
Proof of `Spec/.../schema/alarmBackend__unsafeGetAllAlarms.lean`: `readTx.UnsafeForEach` of `Alarm` at a
readers' state whose alarm bucket is empty walks nothing (`schema.rtForEach_mem`), so the visitor is never
called and `ms` stays nil. Lean-first (prove-ps2-v3alarm, 2026-11-24).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.alarmBackend__unsafeGetAllAlarms
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__UnsafeForEach
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthRealRead
public import Spec.google_golang_org.protobuf.proto.UnmarshalPb

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

theorem schema.alarmBackend.unsafeGetAllAlarms.wp_proof
    (hFE : backend.readTx.UnsafeForEach.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hUnm : proto.UnmarshalPb.spec (GF := GF) (hG := hG))
    (hok : PbCodecOk (EtcdPb.pbAlarmMemC (GF := GF))) :
    schema.alarmBackend.unsafeGetAllAlarms.spec (GF := GF) (hG := hG) := by
  intro abl γ P W Pk Pr be rt rtx rv p Sb hhas hbkt hSb hwf
  wp_start as ⟨#HB, #Hrt, Hh⟩
  iunfold backend.rtHeldF at Hh
  icases Hh with ⟨%nm, Hh⟩
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hppkg : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave Hsi : (schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%bk, #HA, #HAb⟩, -⟩
  ihave #Hbk : backend.isBucket bk mvcc.alarmBI $$ []
  · unfold mvcc.alarmBI
    iapply mvcc.bucketIs_isBucket hID hName hSafe $$ [$Hpkg $HAb]
  -- the walk visits exactly the entries of `alarmBk Sb`
  have hname : mvcc.alarmBI.name = go!"alarm" := rfl
  have hent : ∀ k v, (k, v) ∈ backend.rtForEach rv mvcc.alarmBI ↔ (alarmBk Sb).lookup k = some v := by
    intro k v
    rw [schema.rtForEach_mem hhas hwf k v, hname, hbkt]
  wp_auto
  let I : Nat → IProp GF := fun i => iprop(∃ (sl : GoSlice) (ps : List Loc), ms_ptr ↦ sl ∗ sl ↦* ps ∗
    ownSliceCap Loc sl (DFrac.own 1) ∗
    [∗list] l; x ∈ ps; ((backend.rtForEach rv mvcc.alarmBI).take i).map (fun e => alarmKeyDec e.1),
      EtcdPb.alarmMemOwnC l (alarmMemOf x))
  wp_apply (hFE γ P W Pk Pr be rt rtx (nm := nm) rv p bk mvcc.alarmBI _ I (fun _ _ => iprop(False)))
    $$ [$Hbpkg $HB $Hrt $Hh $Hbk ms] as %err ⟨Hh, Hcase⟩
  · isplitl [ms]
    · simp only [I]
      iexists slice.nil, []
      iframe ms
      isplitl []
      · iapply ownSlice_nil
      isplitl []
      · iapply ownSliceCap_nil
      · simp only [List.take_zero, List.map_nil]
        iapply BigSepL2.bigSepL2_nil.2; iempintro
    iintro !> %i %e %k %v %Hi
    obtain ⟨ek, ev⟩ := e
    have hb := (hent ek ev).1 (List.mem_of_getElem? Hi)
    obtain ⟨-, -, hkey⟩ := alarmBk_lookup_some Sb ek ev hb
    wp_start as ⟨HI, Hl, #Hk, #Hv⟩
    try simp only [I]
    icases HI with ⟨%sl, %ps, Hms, Hsl, Hcap, Hps⟩
    wp_auto
    icases backend.rdB_acc nm rtx k ek p _ $$ [$Hk $Hl] with ⟨%dq, Hks, Hlb⟩
    have wpU := hUnm EtcdPb.pbAlarmMemC hok k ek dq m_ptr
    simp only [EtcdPb.pbAlarmMemC_ty, EtcdPb.pbAlarmMemC_blank, EtcdPb.pbEncC_pbAlarmMemC] at wpU
    wp_apply wpU $$ [$Hppkg $Hks $m] as %err ⟨Hks, %Herr, Hdec⟩
    ihave Hl := Hlb $$ Hks
    have herr : err = GoInterface.nil := Herr ⟨alarmMemOf (alarmKeyDec ek), trivial,
      (EtcdPb.pbAlarmMemC_ufValid _).2 (ufWire_nil _), hkey.symm⟩
    subst herr
    icases Hdec $$ %rfl with ⟨%c, Hc, %Hc⟩
    have hc : c = alarmMemOf (alarmKeyDec ek) := Hc.2.2.2 _ trivial
      ((EtcdPb.pbAlarmMemC_ufValid _).2 (ufWire_nil _)) hkey.symm
    subst hc
    wp_auto
    wp_apply wp_slice_literal (V := Loc) [m_ptr]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    (try wp_auto)
    wp_apply wp_slice_append (V := Loc) _ _ _ _ _ $$ [$Hsl $Hcap $Hsl2] as %sl3 ⟨Hsl, Hcap, -⟩
    (try wp_auto)
    iapply HΦ
    iframe Hl
    ileft
    isplitr
    · ipureintro; rfl
    try simp only [I]
    iexists sl3, ps ++ [m_ptr]
    iframe Hms Hsl Hcap
    rw [List.take_add_one, Hi]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
    iapply BigSepL2.bigSepL2_snoc.2
    iframe Hps
    iexact Hc
  icases Hcase with (⟨%Herr, HI⟩ | ⟨%i, -, Hf⟩)
  · subst Herr
    try simp only [I]
    icases HI with ⟨%sl, %ps, Hms, Hsl, Hcap, Hps⟩
    (try wp_auto)
    ihave Hh := backend.rtHeldF_intro γ P be rtx rv p $$ Hh
    iapply HΦ
    iframe Hh
    isplitr
    · ipureintro; rfl
    iexists ps, _
    iframe Hsl
    rw [List.take_length]
    iframe Hps
    ipureintro
    exact alarmBk_ents_perm Sb hSb _ (schema.rtForEach_nodup hwf) (fun k v => hent k v)
  · iexfalso; iexact Hf

end proof

end EtcdGrove
end Perennial
