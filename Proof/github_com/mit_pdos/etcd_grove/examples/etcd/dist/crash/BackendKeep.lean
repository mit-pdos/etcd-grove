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

/-- **The consistent index stored in the data `D`** (as `metaTermOf` reads the term): `0` when the `meta` bucket
has no `consistent_index` key, otherwise its value's first 8 bytes, big-endian. The stored index of an image at
`i` (`imageRestAt`'s first row) is `i` (`metaIdxOf_encMeta`). -/
def metaIdxOf (D : Data) : w64 :=
  match dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes with
  | none => W64 0
  | some v => beToU64 (v.take 8)

/-- **The stored index of data whose meta `consistent_index` key is `encMeta i`** is `i`. -/
theorem metaIdxOf_encMeta {D : Data} {i : w64}
    (h : dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = encMeta i) : metaIdxOf D = i := by
  unfold metaIdxOf
  rw [h]
  unfold encMeta
  by_cases h0 : i = W64 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    rw [List.take_of_length_le (Nat.le_of_eq (u64Be_length _)), beToU64_u64Be]

/-- **The snapshot index `j` is safe to restart from** (K-4, 2026-12-03; the server's `WalNamesK.sd`, the WAL's
hook for its snapshot records, `walSnapDur`): its `.snap.db` is saved in the member's directory `γd` (a received
snapshot), or the backend's durable-index floor `γf` reached `j` (the apply thread's own snapshot, made after the
backend committed at `j`). -/
def srvSnapSd [HeapGS HasLC.hasLC GF] (γd γf : GName) (j : w64) : IProp GF :=
  iprop(snapSaved γd j ∨ monoNatLbOwn γf (uint.nat j))

/-- **The server's backend payload** (the crash mode's `KB`): the image of each data a crash can leave; the
snapshot counter's authority, at most one past the stored index of each data (`snapRowB2`'s `c ≤ i + 1`; K-3's
item 1); and the backend's durable-index floor's authority, at most the stored index of each data, whose lower
bounds are the WAL's snapshot hook `k.νk.sd` (`srvSnapSd`; K-3's item 2). The keeps' producers owe both bounds
(`notes/etcd-crash-t7.md` § "K-4", the plan). -/
def srvKB [HeapGS HasLC.hasLC GF] (k : SrvKN GF) (Dl Dn : Data) : IProp GF :=
  iprop(bkPayload k.γ k.ρo Dl Dn ∗
    (∃ c : Nat, monoNatAuthOwn k.γm 1 c ∗
      ⌜c ≤ uint.nat (metaIdxOf Dl) + 1 ∧ c ≤ uint.nat (metaIdxOf Dn) + 1⌝) ∗
    (∃ (γf : GName) (f : Nat), ⌜k.νk.sd = srvSnapSd k.γd γf⌝ ∗ monoNatAuthOwn γf 1 f ∗
      ⌜f ≤ uint.nat (metaIdxOf Dl) ∧ f ≤ uint.nat (metaIdxOf Dn)⌝))

/-- **The name `db` of the snapshot directory `k.J` names the backend file `k.i0`, across a crash**: the name's
claim and its crash promise at the claim's history (`fileAtCrashF`'s rows at `durNamed`), with the shared mode's
invariant on the run's roots (`nameCrash_crash` opens it; K-5) and the program's file-system instances (`srvKNOk`'s
`theFs` fact: the new generation's `fileHolds` is at them; K-5). -/
def srvDbName [HeapGS HasLC.hasLC GF] (k : SrvKN GF) : IProp GF :=
  iprop(⌜∃ c, theFs GF = some c⌝ ∗ osSharedInv k.h.R ∗
    ∃ h : NamesH, osNames k.J (.only [go!"db"]) (DFrac.own 1) h ∗ nameCrash h k.J go!"db" (durNamed k.i0))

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

section keepBc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- **T10's law at the closed backend keep** (K-5, 2026-12-03; P6's `hBc`, `notes/etcd-crash-t7.md` § "K-4", the
outline). First phase: the name `db`'s crash promise (`nameCrash_crash`) gives the crashed tree's entry, and the
durable file moves to the new generation (`fileHoldsMDur_crash`). Second phase: the file under its claim is
`fileHolds` at the new generation's invariants; the image is the payload's at `k.Dn`, whose stored index is the
image's `i`; the snapshot row from the WAL's snapshot hook (`srvSnapSd`: saved, or at most the floor `f ≤ i`) and
the counter's bound `c ≤ i + 1`. -/
theorem memberBackend_law_KeepBc (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) :
    memberBackend.law cfg id (KeepBc (G := G)) := by
  intro L L' V' k Q _hQ
  iintro Hk #Hcr Hrest
  iunfold KeepBc at Hk
  icases Hk with ⟨Hf, HKB, Hdn⟩
  iunfold srvDbName at Hdn
  icases Hdn with ⟨%hfs, #Hsh, %h, Hn, #Hnc⟩
  -- first phase: the crashed tree's entry, the file taken
  imod nameCrash_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') [] false V' k.h.R k.J go!"db" (DFrac.own 1) h
      (durNamed k.i0) ⊤ (by simp) $$ Hsh Hrest Hn Hnc with ⟨%hdb, Hrest, -⟩
  unfold durNamed at hdb
  icases fileHoldsMDur_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') [] false V' k.i0 (by simp)
      ⟨k.J, go!"db", hdb⟩ k.Dn $$ Hrest Hf with ⟨Hf, Hrest⟩
  imodintro
  iexists k.i0
  isplitr; · ipureintro; exact hdb
  isplitl [Hrest]; · iexact Hrest
  -- second phase
  iintro %S %σ %l %q %qc Hdo Hp Hc Hnm #Hosi #Hsh' %hfit
  iunfold srvKB at HKB
  icases HKB with ⟨HP, ⟨%c, Hauth, %hc⟩, ⟨%γf, %f, %hsd, Hfa, %hf⟩⟩
  iunfold bkPayload at HP
  icases HP with ⟨-, #Himg⟩
  iunfold bkImgAny at Himg
  icases Himg with ⟨%i, %A, %m, #Hi⟩
  iunfold bkImg at Hi
  icases Hi with ⟨#Hlb, %hp, #Hmv, #Hconf, #Hrow⟩
  have hidx : metaIdxOf k.Dn = i := metaIdxOf_encMeta hp.2.1.1
  rw [hidx] at hc hf
  iunfold memberCrash.memberDurOut at Hdo
  icases Hdo with ⟨Hrs, Hnv, %hdo, Hcert, #Hsd, Hcl⟩
  -- the snapshot row (`snapRowB2`)
  ihave Hrow2 : iprop(monoNatAuthOwn (GF := GF) γf 1 f -∗
      snapRowB2 (hG := ⟨G, etcd_dist.atCtx L'⟩) k.γ cfg.DataDir' σ i k.γd c) $$ []
  · iintro Hfa
    iunfold snapRowB2
    rcases hdo.2.2.2.2.2.2.2 with ⟨-, hb0⟩ | ⟨ms, hsn, hb⟩
    · ileft; ipureintro
      have : σ.b = 0 := by simp [StorContents.b, hb0]
      omega
    · have hbm : σ.b = uint.nat ms.Index' := by simp [StorContents.b, hb]
      iunfold walSnapDur at Hsd
      icases Hsd with (%hn | ⟨%m', %hm', #Hj⟩)
      · rw [hsn] at hn; cases hn
      rw [hsn] at hm'
      cases hm'
      rw [hsd]
      iunfold srvSnapSd at Hj
      icases Hj with (#Hsv | #Hlbf)
      · by_cases hbi : σ.b ≤ uint.nat i
        · ileft; ipureintro; omega
        · iright
          iexists ms.Index'
          isplitr; · ipureintro; omega
          isplitr
          · iapply (show snapSaved (hG := ⟨G, etcd_dist.atCtx L⟩) k.γd ms.Index' ⊢
              snapSaved (hG := ⟨G, etcd_dist.atCtx L'⟩) k.γd ms.Index' from .rfl)
            iexact Hsv
          ileft; ipureintro; omega
      · ihave %hle := monoNatLbOwn_valid γf 1 f (uint.nat ms.Index') $$ Hfa Hlbf
        have hle := hle.2
        ileft; ipureintro; omega
  ispecialize Hrow2 $$ Hfa
  -- the file at the new generation
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hfc⟩ := hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  ihave Hfh : backend.fileHolds (hG := ⟨G, etcd_dist.atCtx L'⟩) (config.backendPathOf cfg.DataDir') k.Dn
      $$ [Hf Hp Hc Hnm]
  · unfold backend.fileHolds
    rw [backend.onFs_some hfs']
    unfold backend.fileHoldsF
    iexists k.h.R, config.snapDirOf cfg.DataDir', go!"db", DFrac.own q, k.J, qc, namesOf V' k.J (.only [go!"db"])
    isplitr; · ipureintro; exact ⟨bootSnap.backendPathOf_child _, bootSnap.nameOk_db, hfit⟩
    iframe Hosi Hsh' Hp Hc Hnm
    unfold bbolt.nameHolds
    ileft
    iexists k.i0
    ihave Hm := fileHoldsMDur_holds (hG := ⟨G, etcd_dist.atCtx L'⟩) k.i0 k.Dn $$ Hf
    iframe Hm
    ipureintro
    rw [memberCrash.namesOf_only_cur]; exact hdb
  imodintro
  iexists i, A, k.Dn, m
  isplitl [Hrs Hnv Hcert Hcl]
  · iunfold memberCrash.memberDurOut
    iframe Hrs Hnv Hcert Hsd Hcl
    ipureintro; exact hdo
  iunfold memberImageRowsR
  isplitr [Hfh Hrow2 Hauth]
  · iunfold bkImg
    iframe Hlb Hconf
    isplitr; · ipureintro; exact hp
    isplitr
    · icases Hmv with ⟨%u, #Hu⟩
      iexists u
      iapply (mvcc.api.mvccImage_gen G L L' k.Dn _ _ u).1
      iexact Hu
    iapply (show confRowW (hG := ⟨G, etcd_dist.atCtx L⟩) k.γ.cl i k.Dn m ⊢
      confRowW (hG := ⟨G, etcd_dist.atCtx L'⟩) k.γ.cl i k.Dn m from .rfl)
    iexact Hrow
  iframe Hfh
  iexists c
  iframe Hrow2 Hauth

end keepBc

end bkImage
end EtcdGrove
end Perennial
