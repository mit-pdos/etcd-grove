/-
Lean-first (no Rocq counterpart).

The proof of `enc.str`: `u64` of the length, then the bytes appended.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__str
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__u64
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireLemmas
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

theorem enc.str.wp_proof (wp_u64 : enc.u64.spec (GF := GF) (hG := hG)) :
    enc.str.spec (GF := GF) (hG := hG) := by
  intro e bs s
  wp_start as He
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hslen
  wp_apply wp_u64 $$ [$He] as He
  unfold encOwn
  icases He with ⟨%sl, He, Hsl, Hcap⟩
  wp_auto
  wp_apply wp_string_to_bytes as %sl2 ⟨Hsl2, -⟩
  wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl2] as %sl' ⟨Hsl, Hcap, -⟩
  iapply HΦ
  iexists sl'
  unfold encStr
  rw [← List.append_assoc]
  iframe

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
