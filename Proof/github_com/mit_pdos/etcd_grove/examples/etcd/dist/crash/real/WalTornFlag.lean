/- Lean-first (no Rocq counterpart).

The T3 torn flag's owner invariant (I-W, I-S; WAL lead 66, codex-1 #92 7678860193 and its conditions): one per-member
monotone flag `γT` (`ClusterNames.tornF id`, allocated clear by `tornFlags_alloc`), whose authority sits with the WAL's
owner under the same area `a` and incarnation `i` as the files at rest, and whose persistent lower bound
`monoNatLbOwn γT 1` is the non-return witness `NR`. Set (`1`) only where a torn incarnation with a nonempty writing
history is known (`walKeepR_vse`'s torn arm): then the files are `walRestTornAt` (WAL lead 62), which crosses any number
of crashes at incarnation `0` with the same history. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalTornRest

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalKeepR

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist walNz)

section tornFlag
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **A set flag crosses a crash with its files** (`walRestTornAt_crash`): at the new generation's incarnation `0`, the
same history and abstract state, still set. With `tornFlagR_clear` for a clear flag, the owner's flag crosses every
crash before `Start`. -/
theorem tornFlagR_crash_set (γT : GName) (a : WalA GF) (W' : WalFs.WalGS GF) (i : Nat) (Hc : WalHist) (w : WalAbs) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗ monoNatAuthOwn (GF := GF) γT 1 1 ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i) ∗ ⌜walNz Hc ≠ []⌝ ∗
      walRestRepAt a i Hc w ⊢
      tornFlagR γT { a with W := W' } 0 Hc ∗ walRestRepAt { a with W := W' } 0 Hc w := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcw, Ha, #Ht, %hz, Hf⟩
  ihave Hr := walRestTornAt_crash a W' i Hc w $$ [Hcw Hf]
  · iframe Hcw
    iunfold walRestTornAt
    iframe Hf Ht
  iunfold walRestTornAt at Hr
  icases Hr with ⟨Hf', #Ht'⟩
  iframe Hf'
  iunfold tornFlagR
  iexists 1
  iframe Ha
  isplitr
  · ipureintro; omega
  iintro -
  iframe Ht'
  ipureintro; exact hz


end tornFlag

end WalKeepR
end Skel
end etcd_dist
end EtcdGrove
end Perennial
