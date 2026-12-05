/-
The proof of `grpc.transportFailure` (`Spec/google_golang_org/grpc/transportFailure.lean`): the code
is an element of `transportFailureCodes`' slice (grpc's package fact `grpcInit`), at the index
`modelChooseN` returns, none of which is `OK` (`grpcTransportFailureCodes_ne_OK`).
-/
module

public import Spec.google_golang_org.grpc.transportFailure

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.transportFailure.wp_proof
    (wp_choose : grpc.modelChooseN.spec (GF := GF) (hG := hG))
    (wp_New : status.New.spec (GF := GF) (hG := hG)) :
    grpc.transportFailure.spec (GF := GF) (hG := hG) := by
  intro desc
  wp_start
  ihave #Hi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcInit (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, -, -, -, ⟨%sl, #Hg, #Hsl⟩, -⟩
  ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
  obtain ⟨Hl1, Hl2⟩ := Hsll
  wp_auto
  wp_apply wp_choose as %i %Hc
  have hlen : sint.Z sl.len = 16 := by
    rw [_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcTransportFailureCodes_length] at Hl1
    unfold sint.nat at Hl1
    have e : sint.Z sl.len = BitVec.toInt sl.len := rfl
    omega
  rw [hlen] at Hc
  obtain ⟨Hc1, -⟩ := Hc
  obtain ⟨hi0, hi16⟩ := Hc1 (by omega)
  rw [hlen, ite_eq_left_of_eq_true _ _ (eq_true ⟨hi0, hi16⟩)]
  obtain ⟨c, hc⟩ : ∃ c, _root_.Perennial.go_etcd_io.etcd.cache.v3.grpcTransportFailureCodes[(sint.Z i).toNat]? = some c :=
    ⟨_, List.getElem?_eq_getElem (by rw [_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcTransportFailureCodes_length]; omega)⟩
  wp_apply (wp_load_slice_index (V := w32) sl (sint.Z i) _ DFrac.discard c (by omega)) $$ [$Hsl] as -
  · ipureintro; simpa using hc
  (try wp_auto)
  wp_apply wp_New as %st #Hst
  (try wp_auto)
  iapply HΦ
  iexists c
  iframe Hst
  ipureintro
  have hne := _root_.Perennial.go_etcd_io.etcd.cache.v3.grpcTransportFailureCodes_ne_OK c
    (List.mem_of_getElem? hc)
  intro h
  exact hne (go.intoVal_inj h)

end proof

end EtcdGrove
end Perennial
