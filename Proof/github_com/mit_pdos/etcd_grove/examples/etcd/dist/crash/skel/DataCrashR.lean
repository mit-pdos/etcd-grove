/- Lean-first (no Rocq counterpart).

**D10: the data store's crash law over the real image, its pure part** (K3 row D10; I-B, I-L, I-S;
`notes/crash-dev/obligations.md`, row D10: the prototype `robust/DataCrash.lean` is not reused, only its case
structure). A crash leaves the backend's crash record's durable or pending data (bbolt's `boltCrashRec`, `tx.go:615-624`),
or, with a rename of a received image in flight (`backend.go:70-77`), the image; it drops the pending data and the
rename. Here, over the concrete directory `DA` and its image `dataAOfR`:

* `daRest d0 Dl D'`: the directory at rest after a crash that left the backend `D'` (received images kept; the
  provenance kept if `D' = Dl`, the durable data, else `none`);
* `dataAbsCrash_keep`: a crash at the record `(Dl, Dn)` leaving `Dl` or `Dn` is K1's `dataAbsCrash` through `αd`;
* `dataAbsCrash_ren`: a crash with the rename of `j` in flight leaving the image is K1's `dataAbsCrash` (its third case);
* `MOk_daRest`: K1's `MOk` crosses either (`MOk_crash`).

Defs tier: definitions and pure lemmas. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.DataStoreKB
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MemberCrash

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open go_etcd_io.raft.v3
open Perennial.EtcdGrove.Skel.Model (Img MOk)

section pure
variable [GooseExts]
variable {Conf : Type} {confAt : List LogEntry → Conf} (confOf : backend.Data → Conf)

/-- **The directory at rest after a crash that left the backend `D'`** of the crash record whose durable data is `Dl`
(I-B: no pending data, no rename in flight; the received images kept, `snap/db.go:39-80` writes each durably; I-S: the
provenance kept with the durable data, `none` for the pending commit's, K1's `dataAbsCrash`, ledger route (i)). -/
def daRest (d0 : DA) (Dl D' : backend.Data) : DA :=
  open Classical in
  { d0 with db := some D', pend := none, ren := none, prov := if D' = Dl then d0.prov else none }

/-- **The rename's crash outcome** (I-S; `backend.go:70-77`): the image `<j>.snap.db` became `db`. -/
def daRestRen (d0 : DA) (j : Nat) (Ds : backend.Data) : DA :=
  { db := some Ds, pend := none, snaps := GMap.delete j d0.snaps, ren := none, prov := some j }

/-- **A crash keeps the durable or the pending data** (I-B; `tx.go:615-624`): through `αd`, K1's `dataAbsCrash`. -/
theorem dataAbsCrash_keep (d0 : DA) {Dl Dn D' : backend.Data} (hD : D' = Dl ∨ D' = Dn) :
    Skel.Model.dataAbsCrash (skelPB Conf confAt) (dataAOfR confOf (daCur d0 Dl Dn)) (dataAOfR confOf (daRest d0 Dl D')) := by
  by_cases he : Dn = Dl
  · have hD' : D' = Dl := by
      rcases hD with h | h
      · exact h
      · exact h.trans he
    subst hD'
    left; simp [dataAOfR, daCur, daRest, he]
  · rcases hD with rfl | rfl
    · left; simp [dataAOfR, daCur, daRest, he]
    · right; left
      exact ⟨dataOfR confOf D', by simp [dataAOfR, daCur, he], by simp [dataAOfR, daCur, daRest, he]⟩

/-- **A crash with the rename of the received image `j` in flight may leave the image** (I-S; `backend.go:70-77`):
through `αd`, K1's `dataAbsCrash`'s third case. -/
theorem dataAbsCrash_ren (d : DA) {j : Nat} {Ds : backend.Data} (hr : d.ren = some j) (hs : d.snaps.lookup j = some Ds) :
    Skel.Model.dataAbsCrash (skelPB Conf confAt) (dataAOfR confOf d) (dataAOfR confOf (daRestRen d j Ds)) := by
  right; right
  refine ⟨j, dataOfR confOf Ds, by simp [dataAOfR, hr], by simp [dataAOfR, hs], ?_⟩
  simp only [dataAOfR, daRestRen]
  congr 1
  funext k
  by_cases hk : k = j
  · subst hk; simp [Skel.Model.eraseSnap]
  · simp [Skel.Model.eraseSnap, hk, Ne.symm hk]

/-- **`MOk` crosses the crash** (K1 `MOk_crash`), at either outcome. -/
theorem MOk_daRest (d0 : DA) (C : List LogEntry) (A : List Nat) {Dl Dn D' : backend.Data} (hD : D' = Dl ∨ D' = Dn)
    (hM : MOk (P := skelPB Conf confAt) C (dataAOfR confOf (daCur d0 Dl Dn)) A) :
    MOk (P := skelPB Conf confAt) C (dataAOfR confOf (daRest d0 Dl D')) A :=
  Skel.Model.MOk_crash hM (dataAbsCrash_keep confOf d0 hD)

theorem MOk_daRestRen (d : DA) (C : List LogEntry) (A : List Nat) {j : Nat} {Ds : backend.Data}
    (hr : d.ren = some j) (hs : d.snaps.lookup j = some Ds)
    (hM : MOk (P := skelPB Conf confAt) C (dataAOfR confOf d) A) :
    MOk (P := skelPB Conf confAt) C (dataAOfR confOf (daRestRen d j Ds)) A :=
  Skel.Model.MOk_crash hM (dataAbsCrash_ren confOf d hr hs)

end pure

section law
open Iris Iris.BI
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The data store's crash law, option (A)** (ledger 2026-12-11 "D10 (A)"; I-B, I-L, I-S): the text of
`dataStoreR_crash.spec` as raftcrash's edit has it (`raftcrash-real` @ c2339d7c8c, `skel/MemberCrash.lean:100`), kept
local until kveq-data merges that branch: the crash's data share `CD` generic (at the real parts
`(∃ Rd, WalU.dataIn (atCtx L) (atCtx L') Q Rd dd V') ∗ idIssueCrashStart L L'`), the WAL's certificates `SD` of the
records `A2`, and the **new** generation's at-rest representation `RestD d'`; (2026-12-12, approved ledger entry
"`dataStoreR_crash.spec` takes the committed bound `K.Clb C` of its slice") the slice's bound `K.Clb C`. -/
abbrev dataStoreA_crash.spec (K : SkelK GF) (γd : GName) (SD WLb : Nat → IProp GF) (DS tokD CD : IProp GF)
    (RestD : DA → IProp GF) : Prop :=
  ∀ (d : DA) (C : List K.P.Ent) (A A2 : List Nat), MOk C (K.αd d) A →
    ⊢ K.Clb C -∗ DS -∗ dataAbsU (GF := GF) γd (1 : Qp).half d -∗ (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ tokD -∗ CD -∗
      crashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
      ∃ (dcur d' : DA) (C' : List K.P.Ent), K.Clb C' ∗
        ⌜C <+: C' ∧ MOk C' (K.αd dcur) (A ++ A2) ∧ Perennial.EtcdGrove.Skel.Model.dataAbsCrash K.P (K.αd dcur) (K.αd d')⌝ ∗
        -- (G5 data post, ledger cefc90390e as amended by amendment 5, E #92) the WAL's commit lower bounds for the
        -- renamed image and the provenance
        (□ ∀ j, ⌜(K.αd dcur).ren = some j ∨ (K.αd dcur).prov = some j⌝ -∗ WLb j) ∗
        RestD d'

end law

end Skel
end etcd_dist
end EtcdGrove
end Perennial
