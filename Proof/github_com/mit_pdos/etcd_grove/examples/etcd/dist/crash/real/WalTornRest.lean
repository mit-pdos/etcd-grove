/- Lean-first (no Rocq counterpart).

The T3 non-return witness at rest (I-W; WAL lead 62, codex-1 #92 7679640474). A saved WAL at rest whose incarnation met
a torn type: its kept files at incarnation `i` (`walRestRepAt`, the form `storeR_allocW33At` takes) with
`walTornI a.dir i` at the same incarnation. A crash keeps the files and the history unchanged (a torn WAL is synced to its
end) and moves the witness to the new generation's incarnation `0` (`walFilesK_torn_crash`), so the owner keeps it across
any number of crashes before `Start`; the store allocated from it records the incarnation in `tornAtR`, and with the
witness that is the store's torn fact (`tornRR`). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepR

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalKeepR

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist)

section tornRest
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **A torn saved WAL at rest** (I-W): the kept files at incarnation `i` (`walRestRepAt`) and the torn witness of that
incarnation (`walTornI a.dir i`, at the area's generation). -/
def walRestTornAt (a : WalA GF) (i : Nat) (Hs : WalHist) (w : WalAbs) : IProp GF :=
  iprop(walRestRepAt a i Hs w ∗ (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i))

instance walRestTornAt_timeless (a : WalA GF) (i : Nat) (Hs : WalHist) (w : WalAbs) :
    Timeless (walRestTornAt a i Hs w) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  unfold walRestTornAt; infer_instance

/-- **A torn saved WAL at rest crosses a crash, still torn** (I-W): the same files, history `Hs` and abstract state `w`
at the new generation's incarnation `0`, torn there (`walFilesK_torn_crash`). The output is the input at the new
generation: the witness crosses every crash before a successful `ReadAll`. -/
theorem walRestTornAt_crash (a : WalA GF) (W' : WalFs.WalGS GF) (i : Nat) (Hs : WalHist) (w : WalAbs) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗ walRestTornAt a i Hs w ⊢
      walRestTornAt { a with W := W' } 0 Hs w := by
  letI := a.ext; letI := a.semOk; letI := a.has
  unfold walRestTornAt
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> simp only [walRestRepAt]
  · iintro ⟨-, H, -⟩; iexfalso; iexact H
  · iintro ⟨-, H, -⟩; iexfalso; iexact H
  iintro ⟨Hcs, ⟨%σ, %id, %cid, Hf, %h⟩, #Ht⟩
  ihave ⟨-, Hf', #Ht'⟩ := walFilesK_torn_crash a W' i id cid σ Hs $$ [Hcs Hf Ht]
  · iframe Hcs Hf Ht
  iframe Ht'
  iexists σ, id, cid
  iframe Hf'
  ipureintro; exact h

/-- **Two crashes before `Start`** (the repeated-crash closure, stated). -/
theorem walRestTornAt_crash_twice (a : WalA GF) (W' W'' : WalFs.WalGS GF) (i : Nat) (Hs : WalHist) (w : WalAbs) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal W' W'') ∗ walRestTornAt a i Hs w ⊢
      walRestTornAt { a with W := W'' } 0 Hs w := by
  iintro ⟨H1, H2, Hr⟩
  ihave Hr := walRestTornAt_crash a W' i Hs w $$ [H1 Hr]
  · iframe H1 Hr
  iapply walRestTornAt_crash { a with W := W' } W'' 0 Hs w
  iframe H2 Hr

/-- **The store allocated from a torn WAL at rest has its torn fact** (I-W): `storeR_allocW33At` records the incarnation
`i` of the files it takes (`tornAtR γw a i`); the witness kept beside them is then `tornRR γw`. -/
theorem walRestTornAt_tornRR (γw : GName) (a : WalA GF) (i : Nat) :
    ⊢ tornAtR (GF := GF) γw a i -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walTornI a.dir i) -∗ tornRR γw :=
  tornRR_intro γw a i

end tornRest

end WalKeepR
end Skel
end etcd_dist
end EtcdGrove
end Perennial
