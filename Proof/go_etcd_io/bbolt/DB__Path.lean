/-
The proof of `Spec/go_etcd_io/bbolt/DB__Path.lean` (2026-12-18, #92 landing 2a): the closer token holds
a share of the `path` field at `γ.path` (`boltCloserQ`, gap 6: any share), at the database its `dblAt` names, which is `db`
(`isBolt`'s core's `dblAt`); `Path` loads it. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.bbolt.DB__Path
public import Proof.go_etcd_io.bbolt.Inv.Bolt
import all Spec.go_etcd_io.bbolt.Api

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

theorem DB.Path.wp_proof : DB.Path.spec (GF := GF) (hG := hG) := by
  intro _ _ _ db γ q
  wp_start as ⟨#Hdb, Hclo⟩
  unfold isBolt isBoltDef isBoltP isBoltCoreP
  icases Hdb with ⟨%p, %sp, %t0, ⟨#Hdbl, -⟩, -⟩
  unfold boltCloserQ
  icases Hclo with ⟨Hc, %dbc, #Hdbc, Hph⟩
  unfold dblAt
  icombine Hdbl Hdbc gives %h
  have hdb : db = dbc := h.2
  subst hdb
  wp_auto
  iapply HΦ
  iframe Hc
  iexists db
  iframe Hdbc Hph

end proof

end bbolt
end EtcdGrove
end Perennial
