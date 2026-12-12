/- Lean-first (no Rocq counterpart).

**The born data store's crash law** (K3 rows D1, D10; I-B, I-L, I-S; the (c) step of D1's plan, kveq HANDOFF
"2026-12-12 (late)"): `dataStoreR_crash.spec` at the born store `dataStoreB` (`DataBorn.lean`), for every sub-state
(`BornPh`) and the crashed disjunct. Each arm's crash lands in K1's `dataAbsCrash`:

* `rest`: the directory crosses unchanged (`restDB_crash`); `dcur = d' = d`;
* `ropen`, `run`: the backend's crash record `(Dl, Dn)` leaves `D' ∈ {Dl, Dn}` (`bkRecAt_crash`, `runB_crash`);
  `dcur = daCur d Dl Dn`, `d' = daRest d Dl D'` (`dataAbsCrash_keep`: the provenance kept with the durable data, `none`
  for the pending commit's);
* `ren j`: the rename of `<j>.snap.db` onto `db` is kept or lost whole; `dcur = d`, `d'` the directory without the
  rename (`dataAbsCrash`'s first case) or with it done (`daRestRen`, its third case).

This file: the pure assembly of K1's slice `MOk` at the crash (from the frozen state's slice, the payload's committed
bound and the records' certificates turned into stored-index bounds), then the arms.

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBorn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.DataCrashR
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendKeep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalKeepK

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Perennial.EtcdGrove.Skel.Model (Img MOk)

/-! ## The slice at the crash (pure) -/

section pure
variable [GooseExts] {Conf : Type} {confAt : List LogEntry → Conf} (confOf : backend.Data → Conf)

/-- **A record below the durable data's index is safe at the crash record** (I-S, `dbOK`'s first case): the stored
index only grows from the durable to the pending data. -/
theorem dbOK_daCur_of_le (d : DA) {Dl Dn : backend.Data} {j : Nat}
    (hln : uint.nat (metaIdx Dl) ≤ uint.nat (metaIdx Dn)) (hj : j ≤ uint.nat (metaIdx Dl)) :
    Skel.Model.dbOK (skelPB Conf confAt) (dataAOfR confOf (daCur d Dl Dn)) j := by
  left
  intro D hD
  rcases hD with h | h
  · simp [daCur] at h; subst h; exact hj
  · by_cases he : Dn = Dl
    · simp [daCur, he] at h
    · simp [daCur, he] at h; subst h; show j ≤ uint.nat (metaIdx Dn); omega

/-- A received image held by `d` is held at the crash record. -/
theorem dbOK_daCur_of_snap (d : DA) (Dl Dn : backend.Data) {j : Nat} {D : backend.Data}
    (hj : d.snaps.lookup j = some D) :
    Skel.Model.dbOK (skelPB Conf confAt) (dataAOfR confOf (daCur d Dl Dn)) j :=
  .inr ⟨dataOfR confOf D, by simp [daCur, hj]⟩

/-- **`MOk` at the crash record of an open backend** (D10's reassembly, `MOk_of_backendHalf`; the `ropen` and `run`
arms, and `rest` at `Dl = Dn = D0`): from the frozen state's slice at `C` (no pending data, no rename, `db = D0`), a
longer committed bound `C'` of which both data are images, the stored index not decreasing from `D0` through `Dl` to
`Dn`, and each new record `j ∈ A2` below `Dl`'s index or a received image. -/
theorem MOk_bornKeep (d : DA) {C C' : List LogEntry} {A A2 : List Nat} {D0 Dl Dn : backend.Data}
    (hM : MOk (P := skelPB Conf confAt) C (dataAOfR confOf d) A)
    (hren : d.ren = none) (hdb : d.db = some D0) (hCC : C <+: C')
    (hl : Img (skelPB Conf confAt) C' (dataOfR confOf Dl)) (hn : Img (skelPB Conf confAt) C' (dataOfR confOf Dn))
    (h0l : uint.nat (metaIdx D0) ≤ uint.nat (metaIdx Dl)) (hln : uint.nat (metaIdx Dl) ≤ uint.nat (metaIdx Dn))
    (h2 : ∀ j ∈ A2, j ≤ uint.nat (metaIdx Dl) ∨ ∃ D, d.snaps.lookup j = some D) :
    MOk (P := skelPB Conf confAt) C' (dataAOfR confOf (daCur d Dl Dn)) (A ++ A2) := by
  obtain ⟨⟨-, hBs⟩, hc, -, hS, -⟩ := hM
  refine MOk_of_backendHalf confOf d C' (A ++ A2) hl hn (fun j D h => ?_) (fun j hj => ?_) (fun k hk => ?_)
  · have h' : (dataAOfR (confAt := confAt) confOf d).snaps j = some D := by simpa [daCur] using h
    exact ⟨Skel.Model.Img_prefix hCC (hBs j D h'), hc j D h'⟩
  · rcases List.mem_append.1 hj with hA | hA2
    · rcases hS j hA with hall | ⟨D, hD⟩
      · have := hall (dataOfR confOf D0) (.inl (by simp [hdb]))
        exact dbOK_daCur_of_le confOf d hln (by simp only [dataOfR] at this; omega)
      · exact .inr ⟨D, by simpa [daCur] using hD⟩
    · rcases h2 j hA2 with h | ⟨D, hD⟩
      · exact dbOK_daCur_of_le confOf d hln h
      · exact dbOK_daCur_of_snap confOf d Dl Dn hD
  · simp [daCur, hren] at hk

/-- `daCur` at one data that is already `db` with nothing pending is the state itself. -/
theorem daCur_self {d : DA} {D : backend.Data} (hdb : d.db = some D) (hp : d.pend = none) : daCur d D D = d := by
  rw [daCur_same]; cases d; simp_all

/-- **`MOk` during the rename of `j`** (the `ren j` arm; `dcur = d`): the frozen slice at a longer bound, with each new
record `j' ∈ A2` below the durable data's index or a received image, and at most the rename's index or received
(`MOk`'s rename clause). -/
theorem MOk_bornRen (d : DA) {C C' : List LogEntry} {A A2 : List Nat} {Dn : backend.Data} {j : Nat}
    (hM : MOk (P := skelPB Conf confAt) C (dataAOfR confOf d) A)
    (hp : d.pend = none) (hren : d.ren = some j) (hdb : d.db = some Dn) (hCC : C <+: C')
    (h2 : ∀ j' ∈ A2, (j' ≤ uint.nat (metaIdx Dn) ∨ ∃ D, d.snaps.lookup j' = some D) ∧
      (j' ≤ j ∨ ∃ D, d.snaps.lookup j' = some D)) :
    MOk (P := skelPB Conf confAt) C' (dataAOfR confOf d) (A ++ A2) := by
  obtain ⟨hB, hc, hne, hS, hR⟩ := Skel.Model.MOk_prefix hCC hM
  refine ⟨hB, hc, hne, fun j' hj => ?_, fun k hk => ⟨(hR k hk).1, fun j' hj => ?_⟩⟩
  · rcases List.mem_append.1 hj with hA | hA2
    · exact hS j' hA
    · rcases (h2 j' hA2).1 with h | ⟨D, hD⟩
      · left
        intro D hD
        rcases hD with h' | h'
        · simp [hdb] at h'; subst h'; exact h
        · simp [hp] at h'
      · exact .inr ⟨dataOfR confOf D, by simp [hD]⟩
  · rcases List.mem_append.1 hj with hA | hA2
    · exact (hR k hk).2 j' hA
    · have hk' : k = j := by simp [hren] at hk; exact hk.symm
      subst hk'
      rcases (h2 j' hA2).2 with h | ⟨D, hD⟩
      · exact .inl h
      · exact .inr ⟨dataOfR confOf D, by simp [hD]⟩

/-- **A crash at rest is K1's first case** (no pending data, no rename): `d` itself. -/
theorem dataAbsCrash_rest {d : DA} (hp : d.pend = none) (hr : d.ren = none) :
    Skel.Model.dataAbsCrash (skelPB Conf confAt) (dataAOfR confOf d) (dataAOfR confOf d) := by
  left; simp [dataAOfR, hp, hr]

/-- **A crash that loses the rename is K1's first case**: `d` without the rename. -/
theorem dataAbsCrash_renLost {d : DA} (hp : d.pend = none) :
    Skel.Model.dataAbsCrash (skelPB Conf confAt) (dataAOfR confOf d) (dataAOfR confOf { d with ren := none }) := by
  left; simp [dataAOfR, hp]

end pure

/-! ## A record's certificate against the floor (I-S) -/

section cert
open Iris Iris.BI Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **A record's certificate against the floor's authority** (I-S; `srvSnapSd`, `SDK`): record `j` is at most the
floor `f` (record 0, or the floor's lower bound), or its `.snap.db` is saved in the snapshot map `γs`. -/
theorem SDK_floor (γs γf : GName) (f j : Nat) :
    ⊢ Robust.SDK (bkImage.srvSnapSd γs γf) j -∗ monoNatAuthOwn (GF := GF) γf 1 f -∗
      monoNatAuthOwn γf 1 f ∗ (⌜j ≤ f⌝ ∨ ∃ x : w64, ⌜uint.nat x = j⌝ ∗ snapSaved γs x) := by
  iintro Hs Ha
  iunfold Robust.SDK at Hs
  icases Hs with (%h0 | ⟨%x, %hx, #Hx⟩)
  · iframe Ha; ileft; ipureintro; omega
  · iunfold bkImage.srvSnapSd at Hx
    icases Hx with (#Hx | #Hx)
    · iframe Ha; iright; iexists x; iframe Hx; ipureintro; exact hx
    · ihave %h := monoNatLbOwn_valid γf 1 f (uint.nat x) $$ Ha Hx
      iframe Ha; ileft; ipureintro; omega

end cert

end Skel
end etcd_dist
end EtcdGrove
end Perennial
