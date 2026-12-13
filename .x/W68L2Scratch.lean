module

/- W68 lead 2, rule-1 scratch for (A): the one-shot "raft term set" cell of a consistent index.
Producer (the CI's SetRaftTerm transition and the hook's raft-term write), carrier (the commit's `hkcP` fact) and
consumer (the boot-window raft-term read refuting the shot with the pending half), compiled together over the
real definitions (`metaRkOk`'s shape, `metaAfterSave`, `rtAfterSave`, `rtMax`, `hkData`, `hkRdV`). Not built by
any lean_lib. -/

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaReadRBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyOpen

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace W68S

open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver

section s
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- (I-CU) The shot: the CI's raft term has been non-zero since its creation (persistent). -/
def rsSet (g : GName) : IProp GF := dghostVar g DFrac.discard true
/-- (I-CU) The pending half: the CI's raft term has been 0 since its creation (exclusive). -/
def rsPend (g : GName) : IProp GF := dghostVar g (DFrac.own 1) false

instance rsSet_persistent (g : GName) : Persistent (rsSet (GF := GF) g) := by unfold rsSet; infer_instance

/-- (I-CU) The apply side's companion of `ciRaftTerm γ rt` (bundled in `ciRaftTerm` under (A)). -/
def rsA (g : GName) (rt : w64) : IProp GF := iprop((⌜rt = W64 0⌝ ∗ rsPend g) ∨ (⌜rt ≠ W64 0⌝ ∗ rsSet g))
/-- (I-CU) The pair mutex's companion (a conjunct of `ciPairInv` under (A)). -/
def rsP (g : GName) (rt : w64) : IProp GF := iprop(⌜rt = W64 0⌝ ∨ rsSet g)

instance rsP_persistent (g : GName) (rt : w64) : Persistent (rsP (GF := GF) g rt) := by unfold rsP; infer_instance

theorem rs_pend_set (g : GName) : rsPend (GF := GF) g ∗ rsSet g ⊢ False := by
  unfold rsPend rsSet
  iintro ⟨H1, H2⟩
  icases dghostVar_agree g false _ true _ $$ H1 H2 with %H
  exact absurd H (by decide)

/-- (1, producer) **The CI transition** (`SetRaftTerm`, `rtMax`): the apply side's companion moves to the raised
term, shooting the cell when the term first becomes non-zero and keeping the pending half on a zero result; the
pair mutex gets its companion at the raised term. -/
theorem rs_raise (g : GName) (rt r : w64) (E : CoPset) :
    ⊢ rsA (GF := GF) g rt ={E}=∗ rsA g (rtMax rt r) ∗ rsP g (rtMax rt r) := by
  unfold rsA rsP
  iintro (⟨%h0, Hp⟩ | ⟨%h0, #Hs⟩)
  · by_cases hm : rtMax rt r = W64 0
    · imodintro
      isplitl [Hp]
      · ileft; iframe Hp; ipureintro; exact hm
      · ileft; ipureintro; exact hm
    · iunfold rsPend at Hp
      imod dghostVar_update true g false $$ Hp with Hp
      imod dghostVar_persist g 1 true $$ Hp with #Hs
      imodintro
      isplitr
      · iright; isplitr; · ipureintro; exact hm
        iunfold rsSet; iexact Hs
      · iright; iunfold rsSet; iexact Hs
  · have hm : rtMax rt r ≠ W64 0 := rtMax_ne0 (Or.inl h0)
    imodintro
    isplitr
    · iright; iframe Hs; ipureintro; exact hm
    · iright; iexact Hs

/-- (I-CU) `metaRkOk` under (A): the tagged case carries the shot at the physical names' `rs` (`g` here). -/
def metaRkOkA (cl : Cluster) (π : ApplyPhys) (g : GName) (m : MetaCI) (r : Option (w64 × w64)) : IProp GF :=
  iprop((⌜m.1 = W64 0⌝ ∨ □ srvCIPair cl m.1 m.2) ∗
    (⌜m.1 = π.m0.1 ∧ r = π.rk0⌝ ∨ ∃ rt : w64, ⌜r = some (m.1, rt) ∧ rt ≠ W64 0⌝ ∗ rsSet g))

instance metaRkOkA_persistent (cl : Cluster) (π : ApplyPhys) (g : GName) (m : MetaCI) (r : Option (w64 × w64)) :
    Persistent (metaRkOkA (GF := GF) cl π g m r) := by
  unfold metaRkOkA; infer_instance

/-- (2, producer) **The hook's save** (`metaTMR_after_save`'s raft-term row): `UnsafeSave`'s post gives the pair
mutex's companion `rsP g rtm` of the triple it read (under (A), a new conjunct of the post); the tagged row it
writes at a non-zero raft term carries the shot. `hb` is `hook_pairP`'s fact (unchanged). -/
theorem metaRkOkA_after_save (cl : Cluster) (π : ApplyPhys) (g : GName) (mm : MetaCI) (k tm rtm : w64)
    (r : Option (w64 × w64))
    (hb : k ≠ W64 0 → rtm = W64 0 → k = π.m0.1 ∧ mm.1 = k)
    (htm : k ≠ W64 0 → tm ≠ W64 0) :
    metaRkOkA (GF := GF) cl π g mm r ⊢ (⌜k = W64 0⌝ ∨ □ srvCIPair cl k tm) -∗ rsP g rtm -∗
      metaRkOkA cl π g (metaAfterSave mm k tm) (rtAfterSave r k rtm) := by
  iintro #Hr #HP #Hs
  by_cases h0 : k = W64 0
  · have hma : metaAfterSave mm k tm = mm := by unfold metaAfterSave; rw [if_pos h0]
    have hra : rtAfterSave r k rtm = r := by unfold rtAfterSave; rw [if_pos (Or.inl h0)]
    rw [hma, hra]; iexact Hr
  have hfst : (metaAfterSave mm k tm).1 = k := by rw [metaAfterSave_fst, if_neg h0]
  have hsnd : (metaAfterSave mm k tm).2 = (if tm = W64 0 then mm.2 else tm) := by
    unfold metaAfterSave; rw [if_neg h0]
  iunfold metaRkOkA at Hr
  icases Hr with ⟨#Hp0, #Hrk⟩
  iunfold metaRkOkA
  icases HP with (%H0 | #Hpair)
  · exact absurd H0 h0
  isplitr
  · iright; rw [hfst]
    -- the stored term is not 0 (`metaTMR_after_save` takes it from `srvTermPos`)
    rw [hsnd, if_neg (htm h0)]; iexact Hpair
  rw [hfst]
  by_cases hr0 : rtm = W64 0
  · obtain ⟨hk, hmm⟩ := hb h0 hr0
    have hra : rtAfterSave r k rtm = r := by unfold rtAfterSave; rw [if_pos (Or.inr hr0)]
    rw [hra]
    icases Hrk with (%H1 | ⟨%rt, %H1, #Hs1⟩)
    · ileft; ipureintro; exact ⟨hk, H1.2⟩
    · iright; iexists rt; iframe Hs1; ipureintro; rw [← hmm]; exact H1
  · have hra : rtAfterSave r k rtm = some (k, rtm) := by
      unfold rtAfterSave; rw [if_neg (by rintro (h | h) <;> contradiction)]
    rw [hra]
    iunfold rsP at Hs
    icases Hs with (%H | #Hs)
    · exact absurd H hr0
    iright; iexists rtm; iframe Hs; ipureintro; exact ⟨rfl, hr0⟩

/-- The decoded raft-term key of hook keys `d` (`metaRaftTermOf` on the keys). -/
def hkRk (d : GMap (GoString × GoString) GoString) : Option (w64 × w64) :=
  match d.lookup (go_etcd_io.etcd.server.v3.storage.schema.metaName,
      go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes) with
  | some v => if v.length = 16 then some (beToU64 (v.take 8), beToU64 (v.drop 8)) else none
  | none => none

theorem hkRk_hkData {P : BParams} (hP : ciKeys P) (S : Data) : hkRk (hkData P S) = metaRaftTermOf S := by
  unfold hkRk metaRaftTermOf
  simp only [hkData_lookup, ciKeys_hk_rt hP, ↓reduceIte]
  rfl

/-- (I-CU) **`hkcP`'s new row under (A)**: the committed raft-term key is the opened one, or the cell is shot. -/
def hkcRt (π : ApplyPhys) (g : GName) (d : GMap (GoString × GoString) GoString) : IProp GF :=
  iprop(⌜hkRk d = π.rk0⌝ ∨ rsSet g)

/-- (3, carrier) **The commit** (`srvHkcLaw`): the batch lock's row of the stored data `S` gives the protocol's new
row of the committed keys `hkData P S`. -/
theorem hkcRt_of_metaRkOkA (cl : Cluster) (π : ApplyPhys) (g : GName) {P : BParams} (hP : ciKeys P) (m : MetaCI)
    (S : Data) :
    metaRkOkA (GF := GF) cl π g m (metaRaftTermOf S) ⊢ hkcRt π g (hkData P S) := by
  iintro #Hr
  iunfold metaRkOkA at Hr
  icases Hr with ⟨-, (%H | ⟨%rt, -, #Hs⟩)⟩
  · iunfold hkcRt; ileft; ipureintro; rw [hkRk_hkData hP]; exact H.2
  · iunfold hkcRt; iright; iexact Hs

/-- (4, consumer) **The window read**: the reader's view `rv` agrees with the committed keys `d` (`rtHeld_hkc`);
with the pending half (the reader's `ciRaftTerm γ.ci 0`), the protocol's row pins the raft-term key the read
returns (`rt_metaRangeR` at `D := rv.1`, whose `hv` is `hkRdV`'s) to the opened one. -/
theorem window_read (π : ApplyPhys) (g : GName) {P : BParams} (hP : ciKeys P) (rv : RView)
    (hR : hkRdV P rv) :
    rsPend (GF := GF) g ∗ hkcRt π g (hkData P rv.1) ⊢
      rsPend g ∗ ⌜vOf P rv mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes =
          dget rv.1 go_etcd_io.etcd.server.v3.storage.schema.metaName
            go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes ∧
        metaRaftTermOf rv.1 = π.rk0⌝ := by
  iintro ⟨Hp, Hr⟩
  have hv : vOf P rv mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes =
      dget rv.1 go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes :=
    hR _ _ (ciKeys_hk_rt hP) (BParams.ok_of_not_okKey (by decide))
  iunfold hkcRt at Hr
  icases Hr with (%H | #Hs)
  · iframe Hp; ipureintro; exact ⟨hv, (hkRk_hkData hP rv.1) ▸ H⟩
  · iexfalso; iapply rs_pend_set g $$ [$Hp $Hs]

end s

end W68S
end EtcdGrove
end Perennial
