/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/MustUnsafeGetAllLeases.lean` (ax-codec,
2026-12-03; until then a trust-boundary axiom, the function names-only): `tx.UnsafeForEach(Lease, f)`
on the batch transaction (`batchTxBuffered.UnsafeForEach.spec`) walks the bucket's entries in key order;
the visitor reads the value (`txBytes_acc`), decodes it with the protobuf model's `proto.Unmarshal`
(`proto.UnmarshalLease`: a `leaseEnc` decodes to its three fields, no error) into a fresh message, and
appends the message's pointer to `ls`. No visitor errs, so `UnsafeForEach` returns nil and nothing
panics.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.MustUnsafeGetAllLeases
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeForEach
public import Spec.google_golang_org.protobuf.proto.UnmarshalLease

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.storage backend

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [backend_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- The leases decoded so far: the pointers `ps`, one per record of `rs`. -/
def schema.leasesOut (ps : List Loc) (rs : List (w64 × w64 × w64)) : IProp GF :=
  iprop([∗list] p; x ∈ ps; rs,
    ∃ v : go_etcd_io.etcd.server.v3.lease.leasepb.Lease, p ↦ v ∗
      ⌜v.ID' = x.1 ∧ v.TTL' = x.2.1 ∧ v.RemainingTTL' = x.2.2⌝)

set_option goose.wp.extras true

theorem schema.MustUnsafeGetAllLeases.wp_proof
    (hFE : backend.batchTxBuffered.UnsafeForEach.spec (GF := GF) (hG := hG))
    (hU : proto.UnmarshalLease.spec (GF := GF) (hG := hG)) :
    schema.MustUnsafeGetAllLeases.spec (GF := GF) (hG := hG) := by
  intro γ P W Pk b t st bk bi recs Hrecs
  wp_start as ⟨#Hbe, #Ht, Hlk, #Hbk, #Hbi⟩
  ihave #Hpi : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #Hbpi : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_slice_make2 (V := Loc)) as %s0 ⟨Hs0, Hcap0⟩
  · ipureintro; word
  try wp_auto
  wp_apply (hFE γ P W Pk (fun _ => iprop(True)) b t st false bk bi _
      (fun i => iprop(∃ (sl : GoSlice) (ps : List Loc), ls_ptr ↦ sl ∗ sl ↦* ps ∗
        ownSliceCap Loc sl (DFrac.own 1) ∗ ⌜ps.length = i⌝ ∗ schema.leasesOut ps (recs.take i)))
      (fun _ _ => iprop(False))) $$ [$Hbe $Ht $Hlk $Hbi ls Hs0 Hcap0]
    as %err ⟨Hlk, Hr⟩
  · isplitl
    · iexists s0, []
      iframe
      isplitl []
      · ipureintro; rfl
      · iunfold schema.leasesOut; simp only [List.take_zero]; iapply BigSepL2.bigSepL2_nil.2; itrivial
    iintro !> %G %i %e %k %v %He
    wp_start as ⟨HI, Htx, %Hk, #Hkb, #Hvb⟩
    icases HI with ⟨%sl, %ps, Hls, Hsl, Hcap, %Hlen, Hout⟩
    have Hi : i < recs.length := by
      have := List.getElem?_eq_some_iff.1 (Hrecs ▸ He) |>.1
      simpa using this
    have Hei : e = lease.leaseRecEnc recs[i] := by
      rw [Hrecs, List.getElem?_map, List.getElem?_eq_getElem Hi] at He
      simp only [Option.map_some, Option.some.injEq] at He
      exact He.symm
    wp_auto
    iunfold ownWTxG at Htx
    icases txBytes_acc _ _ _ _ _ _ $$ [$Hvb $Htx] with ⟨%dq, Hv, Hback⟩
    rw [Hei]
    simp only [lease.leaseRecEnc]
    wp_apply (hU v dq recs[i].1 recs[i].2.1 recs[i].2.2 _ _) $$ [$Hv $lpb] as ⟨Hv, %v', Hl, %Hv'⟩
    ihave Htx := Hback $$ Hv
    try wp_auto
    wp_apply wp_slice_literal (V := Loc) [lpb_ptr]
    isplitr
    · ipureintro; rfl
    iintro %lit ⟨Hlit, -⟩
    wp_apply wp_slice_append sl _ _ _ _ $$ [$Hsl $Hcap $Hlit] as %sl' ⟨Hsl, Hcap, -⟩
    (try wp_auto)
    iapply HΦ
    iunfold ownWTxG
    iframe Htx
    ileft
    isplitl []
    · ipureintro; rfl
    iexists sl', ps ++ [lpb_ptr]
    iframe
    isplitl []
    · ipureintro; simp [Hlen]
    iunfold schema.leasesOut
    rw [List.take_add_one, List.getElem?_eq_getElem Hi, Option.toList_some]
    iapply (BigSepL2.bigSepL2_snoc (PROP := IProp GF)).2
    iunfold schema.leasesOut at Hout
    iframe
    ipureintro; exact Hv'
  icases Hr with (⟨%Herr, HI⟩ | ⟨%j, ⟨%Hne, -⟩, Hf⟩)
  · subst Herr
    icases HI with ⟨%sl, %ps, Hls, Hsl, Hcap, %Hlen, Hout⟩
    wp_auto
    iapply HΦ
    iframe
    rw [Hrecs, List.length_map, List.take_length] at *
    isplitl []
    · ipureintro; rw [Hlen]
    · iunfold schema.leasesOut at Hout
      iexact Hout
  · iexfalso; iexact Hf

end proof

end EtcdGrove
end Perennial
