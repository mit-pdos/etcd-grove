/-
**A thread token without its top level** (F4, design C, grpc track #81, 2026-12-04;
`notes/specs-only/ledger.md`, the entry of 2026-12-04 on the run contracts' thread token).

`threadTokBelowTop` (the levels `0 … T - 2` of a thread token) is what grpc's run contracts
(`grpcRunOkMd`, `grpcRunNRMd`, `grpcStreamRunOk`) give a run and take back. The handler goroutine's top
level `T - 1` (`threadTok_top`) stays with the server's `handlersWG` for the goroutine's whole life,
backing its unit of the group's counter (`InvGrpcHandlersWG.lean`). The top level exists for every `T`
(`1 < T`) and is not level 0, which etcd's handlers use as the run's own level. Vocabulary of the run
contracts, so importable (`etc/api/grpc.txt`); it belongs in Perennial's `GooseLang/Threads.lean`
(`notes/perennial-changes.md`).
-/
module

public import Perennial.GooseLang.Threads

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

/-! ## Levels below the top -/

section levels
variable {GF : BundledGFunctors} [AllG GF] [hT : ThreadGS GF]

/-- Peeling off the last of `c + 1` levels from `l`. -/
theorem levelsToks_snoc (l c n : Nat) :
    levelsToks (GF := GF) l (c + 1) n ⊣⊢ levelsToks l c n ∗ levelToks (l + c) n := by
  induction c generalizing l with
  | zero =>
    show iprop(levelToks l n ∗ emp) ⊣⊢ iprop(emp ∗ levelToks (l + 0) n)
    rw [Nat.add_zero]
    exact sep_emp.trans emp_sep.symm
  | succ c ih =>
    show iprop(levelToks l n ∗ levelsToks (l + 1) (c + 1) n) ⊣⊢
      iprop((levelToks l n ∗ levelsToks (l + 1) c n) ∗ levelToks (l + (c + 1)) n)
    rw [show l + (c + 1) = (l + 1) + c by omega]
    exact (sep_congr .rfl (ih (l + 1))).trans sep_assoc.symm

/-- **A thread token without its top level** (F4): the levels `0` to `T - 2`. -/
abbrev threadTokBelowTop : IProp GF := levelsToks 0 (hT.threadBound - 1) 1

/-- A thread token is its levels below the top and its top level `T - 1`. -/
theorem threadTok_top :
    threadTok (GF := GF) ⊣⊢ threadTokBelowTop ∗ levelTok (hT.threadBound - 1) := by
  have h := hT.threadBound_gt
  have e := levelsToks_snoc (GF := GF) 0 (hT.threadBound - 1) 1
  rw [Nat.zero_add, show hT.threadBound - 1 + 1 = hT.threadBound by omega] at e
  show threadToks 1 ⊣⊢ _
  rw [threadToks_eq_levels]
  exact e

end levels

end EtcdGrove
end Perennial
