/-
**How a holder of a data directory gets `etcdmain.DataDir.own`** (p2-su-main, 2026-12-24; Lean-first, no Rocq counterpart), from the claims on the
directory's names that the deployments' crash invariant gives (`examples/etcd/dist/crash/m1/DataURestW.lean`, `RestDBw`).

* `own_whole`: all names claimed together, `.except []` (a first start; a restart after a crash that came before `member` was made).
* `own_restart`: `member` claimed for good, `.only [member]`, and the other names apart (a restart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.DataDir

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode
open Fs

namespace etcdmain

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- A directory with one claim, of a fraction `q1 + q2`, on names among which are `member` and `proxy`. -/
theorem DataDir.own_whole (R : Roots) (dir : GoString) (qc q1 q2 : Qp) (j : Ino) (dq : DFrac) (N : NameSet) (h : NamesH)
    (hm : N.Mem go!"member") (hp : N.Mem go!"proxy") :
    (osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗ osNames j N (.own (q1 + q2)) h : IProp GF) ⊣⊢
      (DataDir.there j dq ⟨N, .own q1, h⟩ ⟨N, .own q2, h⟩).own R dir qc := by
  simp only [DataDir.own]
  constructor
  · iintro ⟨H1, H2, H3⟩
    icases (osNames_frac j N q1 q2 h).1 $$ H3 with ⟨H3, H4⟩
    iframe H1 H2 H3 H4
    ipureintro; exact ⟨hm, hp⟩
  · iintro ⟨-, H1, H2, H3, H4⟩
    iframe H1 H2
    iapply (osNames_frac j N q1 q2 h).2
    iframe H3 H4

/-- A directory whose name `member` is claimed apart from the others. -/
theorem DataDir.own_restart (R : Roots) (dir : GoString) (qc : Qp) (j : Ino) (dq dqm dqo : DFrac) (hm ho : NamesH) :
    (osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗ osNames j (.only [go!"member"]) dqm hm ∗
      osNames j (.except [go!"member"]) dqo ho : IProp GF) ⊣⊢
      (DataDir.there j dq ⟨.only [go!"member"], dqm, hm⟩ ⟨.except [go!"member"], dqo, ho⟩).own R dir qc := by
  simp only [DataDir.own]
  constructor
  · iintro ⟨H1, H2, H3, H4⟩
    iframe H1 H2 H3 H4
    ipureintro; constructor
    · exact List.mem_singleton.2 rfl
    · change go!"proxy" ∉ [go!"member"]; decide
  · iintro ⟨-, H1, H2, H3, H4⟩
    iframe H1 H2 H3 H4

end laws

end etcdmain

end EtcdGrove
end Perennial
