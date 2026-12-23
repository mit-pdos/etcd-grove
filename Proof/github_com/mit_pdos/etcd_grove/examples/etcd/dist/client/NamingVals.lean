/-
**The values of the naming workload's checks** (#102 item 7, 2026-12-22): the workload's updates and what the watch
channel and the reads returned, as `naming.go` keeps them, all read-only once built. Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NamingDefs
public import Proof.go_etcd_io.etcd.client.v3.naming.EpDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver naming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section pure
variable [GooseExts]

/-- A request's update, as the watch reports it. -/
def upMUp (u : UpM) : EpUp := ⟨decide (u.op = W8 1), u.key, u.addr⟩

theorem NmId.upMs_ups (d : NmId) : d.upMs.map upMUp = d.ups := by
  cases d <;> simp [NmId.upMs, NmId.ups, NmId.dels, NmId.adds, upMUp, nmDelUp, nmAddUp]

/-- The operations are `Add` and `Delete`. -/
def upMsOk (us : List UpM) : Prop := ∀ u ∈ us, u.op = W8 0 ∨ u.op = W8 1

theorem NmId.upMs_ok (d : NmId) : upMsOk d.upMs := by
  intro u hu
  simp only [NmId.upMs, List.mem_append, List.mem_map] at hu
  rcases hu with ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The addresses a request removes. -/
def upMsDels (us : List UpM) (a : GoString) : Prop := ∃ u ∈ us, u.op = W8 1 ∧ u.key = nmDir ++ a

theorem NmId.upMs_dels (d : NmId) (x : NmAd) : upMsDels d.upMs x.str ↔ x ∈ d.dels := by
  constructor
  · rintro ⟨u, hu, h1, h2⟩
    simp only [NmId.upMs, List.mem_append, List.mem_map] at hu
    rcases hu with ⟨y, hy, rfl⟩ | ⟨y, -, rfl⟩
    · exact nmKey_inj (y := x) h2 ▸ hy
    · exact absurd h1 (by simp)
  · intro h
    exact ⟨⟨W8 1, nmKey x, [], []⟩, by simp only [NmId.upMs, List.mem_append, List.mem_map]; exact Or.inl ⟨x, h, rfl⟩, rfl, rfl⟩

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- **The history `sl`** (a `[][]string`, read-only): the lists `h`. -/
def strsAt (sl : GoSlice) (h : List (List GoString)) : IProp GF :=
  iprop(∃ vs : List GoSlice, sl ↦*□ vs ∗ [∗list] v;l ∈ vs;h, v ↦*□ l)

instance strsAt_persistent (sl : GoSlice) (h : List (List GoString)) : Persistent (strsAt (GF := GF) sl h) := by
  unfold strsAt; infer_instance

/-- **The updates sent `sl`** (a `[]namingOp`, read-only): `ops`. -/
def opsAt (sl : GoSlice) (ops : List (NmId × Bool)) : IProp GF :=
  iprop(∃ vs : List client.namingOp, sl ↦*□ vs ∗ [∗list] v;o ∈ vs;ops, upsAt v.ups' o.1.upMs ∗ ⌜v.ok' = o.2⌝)

instance opsAt_persistent (sl : GoSlice) (ops : List (NmId × Bool)) : Persistent (opsAt (GF := GF) sl ops) := by
  unfold opsAt; infer_instance

end defs

end etcd_dist_client
end EtcdGrove
end Perennial
