/- Lean-first (no Rocq counterpart).

# The server's backend keeps (K-2, 2026-12-03; `notes/k-1-keeps-survey.md` §3, decided by etcd-grove-03)

The concrete pieces the keep slot's backend keeps (`memberKbOf`/`memberKbcOf`, `MemberKeepSlot.lean`) are to be
taken at, in place of the binders `KeepB`/`KeepBc` (theorem A, `EtcdBootCOff.lean`, still at the binders: the
restatement is the next step).

* `srvKB k Dl Dn`: the client payload the server runs its backend with (the crash mode's `KB`): T10's image payload
  `bkPayload` (each data a crash can leave is an image) and the snapshot counter's authority `monoNatAuthOwn k.γm`,
  which no other keep holds (`srvSnapKeepK` holds only its lower bounds; `memberImageRowsR` needs the authority).
  Its bound against the image's index (`snapRowB2`'s `c ≤ i + 1`, or the received-snapshot case) is not part of it
  yet: whether it rides in the payload or in the snapshot directory's invariant is `hBc`'s design (open).
* `KeepBc L k`: the **closed** backend keep (a stopped run's, `.restart true false`/`.stopped`): the durable file
  `fileHoldsMDur k.i0 k.Dn` that the crash-mode `DB.Close` leaves (`<<dbCrashKeep γ i0 Dl Dn>> db.Close()
  <<fileHoldsMDur i0 Dn>>`), the payload at `(Dn, Dn)`, and the name `db` in the snapshot directory `k.J`: its claim
  (`osNames`, exclusive) with its crash promise `nameCrash … (durNamed k.i0)`, as `fileAtCrashF` holds them
  (`backend/FileDur.lean`), so that `nameCrash_crash` gives the crashed tree's `db` entry. Never `False`: every
  piece is what a closed durable file under a durable name owns (`fileAtCrashF`'s own rows, at `durNamed`).
* `KeepB L k`: the **open** backend keep (`.first … true`, `.restart true true`), at the statement level: the
  backend's crash-mode commit invariant with a crashed side (`cmtBodyK … ∨ (crashed ∗ token γt)`, the shape of
  `srvKeepInv`'s P4-4 option 1), its token, and the name `db` as in `KeepBc`. The record `dbCrashKeep` is inside
  `cmtBodyK` (both its running and its stopped side), whose data the commits move; the crash handler opens the
  invariant with `crashed`, takes the body and closes it on the crashed side with the token. Inlined here: the
  backend's own invariant is `cmtInvK` (`inv cmtN (cmtBodyK …)`, no crashed side), and making the backend run with
  this one (`cmtInvKc`, every opener of `cmtInvK` refuting the crashed side with `notCrashed`) is the next step's
  (`notes/etcd-crash-t7.md` § "K-2", its plan).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendImage

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bkImage

open Iris Iris.BI Fs backend

section keeps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- **The server's backend payload** (the crash mode's `KB`): the image of each data a crash can leave and the
snapshot counter's authority. -/
def srvKB [HeapGS HasLC.hasLC GF] (k : SrvKN GF) (Dl Dn : Data) : IProp GF :=
  iprop(bkPayload k.γ k.ρo Dl Dn ∗ ∃ c : Nat, monoNatAuthOwn k.γm 1 c)

/-- **The name `db` of the snapshot directory `k.J` names the backend file `k.i0`, across a crash**: the name's
claim and its crash promise at the claim's history (`fileAtCrashF`'s rows at `durNamed`). -/
def srvDbName [HeapGS HasLC.hasLC GF] (k : SrvKN GF) : IProp GF :=
  iprop(∃ h : NamesH, osNames k.J (.only [go!"db"]) (DFrac.own 1) h ∗
    nameCrash h k.J go!"db" (durNamed k.i0))

/-- **The closed backend keep** at generation `L`: the durable file at `k.Dn`, the payload at `(k.Dn, k.Dn)`, the
name `db`. -/
def KeepBc (L : GooseLocalGS GF) (k : SrvKN GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(fileHoldsMDur k.i0 k.Dn ∗ srvKB k k.Dn k.Dn ∗ srvDbName k)

/-- **The open backend keep** at generation `L` (statement-level shape): the backend's crash-mode commit
invariant at the server's payload, with the crashed side (its token held here), and the name `db`. -/
def KeepB (L : GooseLocalGS GF) (k : SrvKN GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(∃ (γ : BNames) (P : BParams) (W Pk : IProp GF) (γt : GName), ⌜γ.db = k.γb⌝ ∗
    inv cmtN iprop(cmtBodyK γ P W Pk k.i0 (srvKB k) ∨ (crashed (hC := L.goose_crashGS) ∗ token γt)) ∗
    token γt ∗ srvDbName k)

end keeps

end bkImage
end EtcdGrove
end Perennial
