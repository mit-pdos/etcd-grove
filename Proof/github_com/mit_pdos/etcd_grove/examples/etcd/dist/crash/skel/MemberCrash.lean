/- Lean-first (no Rocq counterpart).

**Skeleton K2-restart (d4, 2026-12-11): a created member's crash, and the restart's entry into arm `R`** (design
§1-§3; I-R, I-W, I-B, I-S, I-CU, I-F). The crash composition behind the facade's law (3):
- the member invariant `memberInvU` is opened with the generation's `crashed` and the crash handler's token `γt`.
  Its arm `R` is taken out and replaced by the crashed side; a receipt the handler keeps refutes arm `U`.
- the data store's crash law (`dataStoreR_crash.spec`, K3; finding S2-c's obligation) gives the current data `dcur`,
  at a longer committed bound with `MOk`, and its crash `d'`;
- the WAL's keep's crash law (`walKeep_crash.spec`) gives `w` with its slice `WOk` and its records' certificates `SD`
  (2026-12-11, ruling (B): I-S is the data side's invariant; ledger), and its crash `w'`;
- the data store's crash law takes those certificates and keeps the records available (`dbOK`) at the current data;
  the two committed bounds are comparable, and K1's
  `NodeInv_of_slices_crash` (`Model/Slices.lean`) reassembles `NodeInv` of the crashed node at rest, where K1's
  `recover_ok` (`Model/Recover.lean`) applies: `fresh` with no `Save`, else an image (`member_crash_recover`).

The restart's entry (`memberR_alloc_restart`): from a disk at rest whose K1 node is `NodeInv` with the WAL's records
in `A0`, arm `R` is allocated, its invariant holding the receipts of `A0` (`MOk` from `NodeInv`'s fields: `MOk_of_NodeInv`, the converse
of K1's `NodeInv_of_slices`).

Defs tier: lemmas over hypotheses, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MemberR
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.StoppedImage

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 Perennial.EtcdGrove.Robust
open Perennial.EtcdGrove.Skel.Model (Params DataAbs Data WalAbsG RS IF MOk WOk MOk_prefix MOk_sub WOk_prefix WOk_sup
  NodeInv NodeInv_of_slices_crash Node hist WDOk walDurCommitGe walSyncedPos)

section pure
variable {P : Params}

/-- **I-F at a created WAL from `MOk`** (I-F; K1's `IF` and `IF_unborn`): an unsaved WAL's I-F is `MOk`'s I-B, a saved
one's is trivial. -/
theorem IF_of_MOk {C : List P.Ent} {w : WalAbsG P.Md (RS P)} {d : DataAbs P} {A : List Nat}
    (hne : w ≠ .none) (hM : MOk C d A) : IF P C w d := by
  rcases w with _ | ⟨md, H, m⟩
  · exact absurd rfl hne
  · exact Perennial.EtcdGrove.Skel.Model.IF_made md H m hM.1.1

/-- **Every snapshot record of a WAL history** (I-S: what `NodeInv.iS` ranges over; the receipts a restart starts
with). -/
def allRecs (H : List (RS P)) : List Nat := H.flatMap (fun σ => σ.recs)

theorem mem_allRecs {H : List (RS P)} {j : Nat} : j ∈ allRecs H ↔ ∃ σ ∈ H, j ∈ σ.recs := by
  simp [allRecs]

/-- **The joint recovery condition from the data store's bounds** (I-S; ledger "T3 restart consumer"): the data post's
`WLb j ∨ NRw` at the rename and provenance, with the keep's wand on `WLb`, give `Wd` at both or the witness `NRw`. -/
theorem joint_of_lb {GF : BundledGFunctors} (r p : Option Nat) (Wd : Nat → Prop) (WLb : Nat → IProp GF)
    (NRw : IProp GF) [Persistent NRw] :
    ⊢ (□ ∀ j, ⌜r = some j ∨ p = some j⌝ -∗ WLb j ∨ NRw) -∗ (□ ∀ j, WLb j -∗ ⌜Wd j⌝) -∗
      (⌜(∀ k, r = some k → Wd k) ∧ ∀ j, p = some j → Wd j⌝ ∨ NRw) := by
  iintro #Hd #Hw
  cases r with
  | none =>
    cases p with
    | none => ileft; ipureintro; exact ⟨(fun k h => nomatch h), (fun j h => nomatch h)⟩
    | some j =>
      icases Hd $$ %j %(.inr rfl) with (Hl | Hn)
      · ihave %h := Hw $$ %j Hl
        ileft; ipureintro; exact ⟨(fun k h' => nomatch h'), fun j' h' => by cases h'; exact h⟩
      · iright; iexact Hn
  | some k =>
    icases Hd $$ %k %(.inl rfl) with (Hl | Hn)
    · ihave %hk := Hw $$ %k Hl
      cases p with
      | none => ileft; ipureintro; exact ⟨fun k' h => (by cases h; exact hk), fun j h => nomatch h⟩
      | some j =>
        icases Hd $$ %j %(.inr rfl) with (Hl' | Hn')
        · ihave %h := Hw $$ %j Hl'
          ileft; ipureintro; exact ⟨fun k' h' => (by cases h'; exact hk), fun j' h' => (by cases h'; exact h)⟩
        · iright; iexact Hn'
    · iright; iexact Hn

end pure

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable (K : SkelK GF) [hCP : ∀ C, Persistent (K.Clb C)] [hCT : ∀ C, Timeless (K.Clb C)]

/-- **The WAL's receipts are among the member's** (I-S): each receipt is in the authority's map. -/
theorem rcpts_sub (γa : GName) (A : GMap Nat Unit) :
    ∀ A2 : List Nat, ⊢ rcpts (snapAvailR (GF := GF) γa) A2 -∗ ghostMapAuth γa 1 A -∗
      ⌜∀ j ∈ A2, j ∈ A.domList⌝
  | [] => by iintro - -; ipureintro; intro j hj; cases hj
  | j :: A2 => by
    iintro #Hr Ha
    iunfold rcpts at Hr
    ihave Hj := Hr $$ %j
    ihave Hj2 := Hj $$ []
    · ipureintro; exact List.mem_cons_self
    iunfold snapAvailR at Hj2
    ihave %h1 := ghost_map_lookup $$ Ha Hj2
    ihave Hr' : rcpts (snapAvailR (GF := GF) γa) A2 $$ []
    · iunfold rcpts; iintro !> %x %hx; iapply Hr; ipureintro; exact List.mem_cons_of_mem _ hx
    ihave %h2 := rcpts_sub γa A A2 $$ Hr' Ha
    ipureintro
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (GMap.mem_dom_list A x).2 (by show (A.lookup x).isSome; rw [h1]; rfl)
    · exact h2 x hx

/-- **The data store's crash law** (K3; I-B, I-L, I-S; finding S2-c). The store's invariant `DS` (persistent), the
member's half at the frozen `d` with its slice `MOk C (αd d) A`, the store's token and the generation's `crashed` give
the current data `dcur` (the frozen `d` moved by the payload's commits since the open or the last refreeze: K1's
`MOk_commitWrite`/`MOk_commitSync` chain, the stored index only growing between installs, `RunInv.dle`) with its slice
at a longer committed bound, its crash `d'` (`dataAbsCrash`, at rest), and the next generation's at-rest
representation `RestD w' d'`. Sources: `R/DataCrash.lean`'s `dataBody_crash` with the KB payload replaced by I-L.
(2026-12-11, ruling (A), the data side's R1; kveq's ledger entry "dataStoreR_crash.spec takes the crash's data share"):
the crash's input `CD`, generic here (the facade's: what the WAL area's crash hands back, `CrD`, with the issuer's crash
rest, `CrI`). An open backend's surviving data, a rename in flight and a linked but unsynced snapshot are decided by
the file system's crash, so `d'` is read off it, and `RestD w' d'` is the next generation's directly. (2026-12-12, ledger "`dataStoreR_crash.spec`
takes the committed bound `K.Clb C` of its slice", approved: the slice's bound `C` is an input, the member invariant's
`Clb C`; the store's payload knows only its own bound, which the post's `C'` must extend.) -/
abbrev dataStoreR_crash.spec (γd : GName) (SD WLb : Nat → IProp GF) (HN : IProp GF) (DS tokD CD : IProp GF) (RestD : WalAbs → DA → IProp GF) :
    Prop :=
  ∀ (w w' : WalAbs) (d : DA) (C : List K.P.Ent) (A A2 : List Nat),
    MOk C (K.αd d) A → Perennial.EtcdGrove.Skel.Model.walAbsCrashG (K.αw w) (K.αw w') →
    ⊢ (□ ∀ j, WLb j -∗ ⌜Perennial.EtcdGrove.Skel.Model.walDurCommitGe (K.αw w) j ∧
        (0 < j → Perennial.EtcdGrove.Skel.Model.walSyncedPos (K.αw w))⌝) -∗
      -- (I-W; WAL lead 73, ledger "The slot pins the keep's list name") the keep's wand for the generation's handed
      -- non-empty log (`walKeep_crash.spec`'s): the floor's running case
      (□ (HN -∗ ⌜Perennial.EtcdGrove.Skel.Model.walSyncedPos (K.αw w)⌝)) -∗
      K.Clb C -∗ DS -∗ dataAbsU (GF := GF) γd (1 : Qp).half d -∗ (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ tokD -∗ CD -∗
      crashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
      ∃ (dcur d' : DA) (C' : List K.P.Ent), K.Clb C' ∗
        ⌜C <+: C' ∧ MOk C' (K.αd dcur) (A ++ A2) ∧ Perennial.EtcdGrove.Skel.Model.dataAbsCrash K.P (K.αd dcur) (K.αd d')⌝ ∗
        -- (G5 data post, ledger cefc90390e as amended by amendment 5, E #92) the WAL's commit lower bounds for the
        -- renamed image and the provenance
        (□ ∀ j, ⌜(K.αd dcur).ren = some j ∨ (K.αd dcur).prov = some j⌝ -∗ WLb j) ∗
        RestD w' d'

/-- **The data store's crash law with the joint bound** (I-L, I-B, I-S; ledger "T3 restart consumer", codex-1 #92
7677924839/7677958705): `dataStoreR_crash.spec` whose bound for the renamed image and the provenance is `WLb j ∨ NR w`,
`NR w` the pinned non-return witness of the WAL `w` at the crash (WAL lead 41's: a torn `Save` whose `ReadAll` never
returns, so a restart from it never reaches catch-up; `nonissues/etcd-wal-torn-type-revives-dangling-snapshot.md`). In
that window (T3) the restart has renamed `<j>.snap.db` above the WAL's durable commit, so `WLb j` is false; `NR` never
yields a commit. -/
abbrev dataStoreR_crashN.spec (γd : GName) (SD WLb : Nat → IProp GF) (NR : WalAbs → IProp GF) (HN : IProp GF)
    (DS tokD CD : IProp GF) (RestD : WalAbs → DA → IProp GF) : Prop :=
  ∀ (w w' : WalAbs) (d : DA) (C : List K.P.Ent) (A A2 : List Nat),
    MOk C (K.αd d) A → Perennial.EtcdGrove.Skel.Model.walAbsCrashG (K.αw w) (K.αw w') →
    ⊢ (□ ∀ j, WLb j -∗ ⌜Perennial.EtcdGrove.Skel.Model.walDurCommitGe (K.αw w) j ∧
        (0 < j → Perennial.EtcdGrove.Skel.Model.walSyncedPos (K.αw w))⌝) -∗
      -- (I-W; WAL lead 73's wand, as in `dataStoreR_crash.spec`)
      (□ (HN -∗ ⌜Perennial.EtcdGrove.Skel.Model.walSyncedPos (K.αw w)⌝)) -∗
      K.Clb C -∗ DS -∗ dataAbsU (GF := GF) γd (1 : Qp).half d -∗ (□ ∀ j, ⌜j ∈ A2⌝ → SD j) -∗ tokD -∗ CD -∗
      crashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
      ∃ (dcur d' : DA) (C' : List K.P.Ent), K.Clb C' ∗
        ⌜C <+: C' ∧ MOk C' (K.αd dcur) (A ++ A2) ∧ Perennial.EtcdGrove.Skel.Model.dataAbsCrash K.P (K.αd dcur) (K.αd d')⌝ ∗
        (□ ∀ j, ⌜(K.αd dcur).ren = some j ∨ (K.αd dcur).prov = some j⌝ -∗ WLb j ∨ NR w) ∗
        RestD w' d'

omit hCP hCT in
/-- **A store whose bounds are all `WLb`** meets the joint law at every `NR` (I-S; the producers that never leave a T3
rename behind, and every producer until the born store carries `NR`). -/
theorem dataStoreR_crashN_of_crash {γd : GName} {SD WLb : Nat → IProp GF} (NR : WalAbs → IProp GF) {HN : IProp GF}
    {DS tokD CD : IProp GF}
    {RestD : WalAbs → DA → IProp GF} (h : dataStoreR_crash.spec K γd SD WLb HN DS tokD CD RestD) :
    dataStoreR_crashN.spec K γd SD WLb NR HN DS tokD CD RestD := by
  intro w w' d C A A2 hm hw
  iintro #Hwlb #Hhn HC HDS Hd HSD Ht HCD #Hcr
  imod h w w' d C A A2 hm hw $$ Hwlb Hhn HC HDS Hd HSD Ht HCD Hcr with ⟨%dcur, %d', %C', HC', %hd, #Hlb, HR⟩
  imodintro
  iexists dcur, d', C'
  iframe HC' HR
  isplitr
  · ipureintro; exact hd
  · iintro !> %j %hj
    ileft; iapply Hlb $$ %j %hj

/-- **The WAL's keep's crash law** (K3; I-R, I-W, I-S). `WK` is what a running generation keeps of its WAL: before
`Open`'s handover the closed WAL at rest, after it the live representation (raft's `rnDurInvK` with its WAL slot,
C11). It gives a created WAL state `w` with K1's slice, the certificates `SD` of its snapshot records, its crash `w'`,
the next generation's at-rest representation (`RestW w'`) and raft's crashed state (`Proto w'`). (2026-12-11, ruling
(B), ledger: I-S is the data side's invariant. A record's certificate `SD j` is what the WAL knows of record `j`, the
dist's `srvSnapSd`: its `.snap.db` saved or the backend durable through it, which etcd writes before the record,
`rafthttp/http.go:279`, `server.go:2140`; the data store's crash law turns it into `dbOK`. Until then the post gave
the member's receipts `rcpts (snapAvailR γa) A`, which the WAL cannot mint.) (2026-12-11, R1, ledger: the crash's
input `CW`, generic here, and its leftover `CD`. Which prefix of a saved WAL survives is decided by the OS crash, so the
law takes the crash's input (the facade's `CrW`: the file system's crash rest) and gives the next generation's `RestW
w'` directly; the WAL area's crash consumes the whole input and hands back the data directory's share `CD`. Until then
it gave `RestW w'` from `crashed` alone, which only a WAL with no `Save` meets.) (G5, ledger cd51ae7529/5a7264a25f,
E 7648647972: `WLb j`, a lower bound on the WAL's durable commit as the data store receives it, bounds every crash of
`w`, `walDurCommitGe`, and a positive one is synced, `walSyncedPos`.) -/
abbrev walKeep_crash.spec (SD : Nat → IProp GF) (WLb : Nat → IProp GF) (HN : IProp GF) (WK tokW CW CD : IProp GF)
    (RestW Proto : WalAbs → IProp GF) : Prop :=
  ⊢ WK -∗ tokW -∗ CW -∗ crashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
      ∃ (w w' : WalAbs) (C : List K.P.Ent) (A : List Nat),
        ⌜K.αw w ≠ .none ∧ WOk C (K.αw w) A ∧ Perennial.EtcdGrove.Skel.Model.walAbsCrashG (K.αw w) (K.αw w')⌝ ∗
        K.Clb C ∗ (□ ∀ j, ⌜j ∈ A⌝ → SD j) ∗
        -- (I-W; G5, ledger cd51ae7529, E 7648647972) the WAL's commit lower bounds, as the data store holds them
        (□ ∀ j, WLb j -∗ ⌜Perennial.EtcdGrove.Skel.Model.walDurCommitGe (K.αw w) j ∧
          (0 < j → Perennial.EtcdGrove.Skel.Model.walSyncedPos (K.αw w))⌝) ∗
        -- (I-W; WAL lead 65, ledger "The keep's crash reads a non-empty handed log") `HN`, a non-empty handed log
        -- (the real keep's `walHandedNz ν`), makes the crashed WAL's synced prefix write a record
        (□ (HN -∗ ⌜Perennial.EtcdGrove.Skel.Model.walSyncedPos (K.αw w)⌝)) ∗
        RestW w' ∗ Proto w' ∗ CD

/-- **A created member's crash** (the facade's law (3), component level; I-R, I-W, I-B, I-S, I-F). From the member
invariant (arm `R`; the handler's token `γt` and a receipt), the WAL's keep (`walKeep_crash.spec`, its records'
certificates `SD`) and the data store with
their tokens, and `crashed`: the next generation's at-rest WAL and data `w'`, `d'`, a committed bound `C` at which
K1's crashed node `⟨C, αw w', αd d', none⟩` is `NodeInv` (so `recover_ok` applies), raft's crashed state `Proto w'`,
and raft's part of arm `R` (`memberRaftU` if `StartNode` had not run: the crash keeps `raftState … init`). Uses K1's
`MOk_prefix`, `WOk_prefix`, `WOk_sup`, `MOk_sub`, `IF_unborn`. (I-S; ledger "T3 restart consumer", codex-1 #92
7677924839) `NodeInv` holds at the stopped image (`stopped_image_of_slices_crash`: the provenance projected away), and
the joint condition at the actual `d'`: `WDOk`, or the WAL's non-return witness carried across the crash (`hNRc`). -/
theorem member_crash (hcmp : Clb_cmp.law K.P K.Clb) (RH WH RU FU : IProp GF) (cl : Cluster) (id : w64)
    (γw γd γc γt γa : GName) (k : Nat) (SD WLb : Nat → IProp GF) (WK tokW CW CD CI : IProp GF)
    (RestW : WalAbs → IProp GF) (Proto : WalAbs → IProp GF) (DS tokD : IProp GF) (RestD : WalAbs → DA → IProp GF)
    (NR NR' : WalAbs → IProp GF) [hNRp : ∀ w, Persistent (NR w)]
    (hNRc : ∀ w w', Perennial.EtcdGrove.Skel.Model.walAbsCrashG (K.αw w) (K.αw w') →
      ⊢ NR w -∗ crashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗ NR' w')
    [hDS : Persistent DS] [hWK : Persistent WK]
    {HN : IProp GF} (hW : walKeep_crash.spec K SD WLb HN WK tokW CW CD RestW Proto)
    (hD : dataStoreR_crashN.spec K γd SD WLb NR HN DS tokD iprop(CD ∗ CI) RestD) :
    ⊢ memberInvU (GF := GF) K RH WH RU FU cl id γw γd γc γt γa -∗ snapAvailR γa k -∗
      WK -∗ DS -∗
      token (GF := GF) γt -∗ tokW -∗ tokD -∗ CW -∗ CI -∗ crashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
      ∃ (w' : WalAbs) (d' : DA) (C : List K.P.Ent),
        ⌜NodeInv K.P ⟨C, K.αw w', {K.αd d' with prov := none}, none⟩ ∧ (K.αd d').ren = none⌝ ∗
        (⌜WDOk (K.αw w') (K.αd d')⌝ ∨ NR' w') ∗ K.Clb C ∗ RestW w' ∗ RestD w' d' ∗
        Proto w' ∗ ▷ ((memberRaftU cl id ∗ RU) ∨ RH) := by
  iintro #Hm #Hk #Hw #Hds Ht HtW HtD HCW HCI #Hcr
  unfold memberInvU
  imod inv_acc (show (↑memberUN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hm with ⟨Hi, Hclose⟩
  icases Hi with (⟨%w, %d, %C, -, -, -, -, Ha, -, -⟩ | ⟨%d, %A, %C0, Hd, Ha, Hrs, Hc0, Hmk, -, -, Hr⟩ | ⟨-, Ht2⟩)
  · imod Ha
    iexfalso; iapply snapAvailR_empty $$ Hk Ha
  rotate_left
  · imod Ht2
    iexfalso; iapply token_exclusive $$ Ht Ht2
  imod Hclose $$ [Ht] with -
  · inext; iright; iright; iframe Hcr Ht
  imod Hd
  imod Ha
  imod Hc0 with #Hc0
  imod Hmk with %hmk
  imod hW $$ Hw HtW HCW Hcr with ⟨%w, %w', %C2, %A2, %hw, #Hc2, #Hr2, #Hwlb, #Hhn, HRw, HP, HCD⟩
  -- (G5) `Hwlb`, the keep's commit lower bounds' wand: the data post's `WLb j` feeds it (`WDOk`)
  obtain ⟨hne, hwok, hwc⟩ := hw
  imod hD w w' d C0 A.domList A2 hmk hwc $$ Hwlb Hhn Hc0 Hds Hd Hr2 HtD [HCD HCI] Hcr with ⟨%dcur, %d', %C1, #Hc1, %hd, #Hdlb, HRd⟩
  · iframe HCD HCI
  obtain ⟨hC01, hm1, hdc⟩ := hd
  -- (T3, ledger "T3 restart consumer") the joint recovery condition before the crash, then across it
  ihave Hj := joint_of_lb (K.αd dcur).ren (K.αd dcur).prov
    (fun j => walDurCommitGe (K.αw w) j ∧ (0 < j → walSyncedPos (K.αw w))) WLb (NR w) $$ Hdlb Hwlb
  ihave Hj' : |={⊤}=> (⌜WDOk (K.αw w') (K.αd d')⌝ ∨ NR' w') $$ [Hj]
  · icases Hj with (%hwd | #Hn)
    · imodintro; ileft; ipureintro
      exact Perennial.EtcdGrove.Skel.Model.WDOk_crash hwd hwc hdc
    · imod hNRc w w' hwc $$ Hn Hcr with Hn'
      imodintro; iright; iexact Hn'
  imod Hj' with Hj'
  ihave %hcmp12 := hcmp C1 C2 $$ Hc1 Hc2
  have hm2 : MOk C1 (K.αd dcur) A2 := MOk_sub (fun j hj => List.mem_append_right _ hj) hm1
  have hjoin : ∃ C, (C = C1 ∨ C = C2) ∧ MOk C (K.αd dcur) A2 ∧ WOk C (K.αw w) A2 := by
    rcases hcmp12 with h | h
    · exact ⟨C2, .inr rfl, MOk_prefix h hm2, hwok⟩
    · exact ⟨C1, .inl rfl, hm2, WOk_prefix h hwok⟩
  obtain ⟨C, hC, hmC, hwC⟩ := hjoin
  have hinv := Perennial.EtcdGrove.Skel.Model.stopped_image_of_slices_crash hmC hwC (IF_of_MOk hne hmC)
    (fun h => absurd h hne) hwc hdc
  ihave #HC : K.Clb C $$ []
  · rcases hC with rfl | rfl
    · iexact Hc1
    · iexact Hc2
  imodintro
  iexists w', d', C
  iframe HC HRw HRd HP Hr Hj'
  ipureintro
  exact hinv

/-! ## The restart's entry -/

/-- **`MOk` from `NodeInv` at a stopped node** (I-B, I-S; the converse of K1's `NodeInv_of_slices`, for the records
`A` of the WAL's history). -/
theorem MOk_of_NodeInv {C : List K.P.Ent} {w : WalAbsG K.P.Md (RS K.P)} {d : DataAbs K.P}
    (h : NodeInv K.P ⟨C, w, d, none⟩) (hne : ¬ Perennial.EtcdGrove.Skel.Model.allBlank K.P (Perennial.EtcdGrove.Skel.Model.hist w)) (hren : d.ren = none) :
    MOk C d (allRecs (Perennial.EtcdGrove.Skel.Model.hist w)) := by
  refine ⟨⟨h.iB, fun j D hD => (h.iBs j D hD).1⟩, fun j D hD => (h.iBs j D hD).2, h.born hne, fun j hj => ?_,
    fun k hk => by simp [hren] at hk⟩
  obtain ⟨σ, hσ, hj⟩ := mem_allRecs.1 hj
  exact h.iS σ hσ j hj

/-- **Minting a list of receipts** (I-S): the authority grows by `L`, with every receipt of its domain. -/
theorem mint_list (γa : GName) :
    ∀ (L : List Nat) (A : GMap Nat Unit), ⊢ ghostMapAuth (GF := GF) γa 1 A -∗
      (□ ∀ k, ⌜k ∈ A.domList⌝ → snapAvailR (GF := GF) γa k) ==∗
      ∃ A' : GMap Nat Unit, ghostMapAuth γa 1 A' ∗ (□ ∀ k, ⌜k ∈ A'.domList⌝ → snapAvailR (GF := GF) γa k) ∗
        ⌜∀ x, x ∈ A'.domList ↔ x ∈ A.domList ∨ x ∈ L⌝
  | [], A => by
    iintro Ha #Hr
    imodintro; iexists A; iframe Ha Hr; ipureintro; intro x; simp
  | j :: L, A => by
    iintro Ha #Hr
    by_cases hj : (A !! j).isSome
    · imod mint_list γa L A $$ Ha Hr with ⟨%A', Ha', #Hr', %hA'⟩
      imodintro; iexists A'; iframe Ha' Hr'; ipureintro
      intro x; rw [hA']
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact .inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inl ((GMap.mem_dom_list A x).2 hj)
          · exact .inr h
    · have hnone : A.lookup j = none := by
        cases h : A.lookup j with
        | none => rfl
        | some u => exact absurd (by show (A.lookup j).isSome; rw [h]; rfl) hj
      imod ghost_map_insert_persist (GF := GF) (γ := γa) j () hnone $$ Ha with ⟨Ha, #Hj⟩
      ihave #Hr1 : (□ ∀ k, ⌜k ∈ (A.insert j ()).domList⌝ → snapAvailR (GF := GF) γa k) $$ []
      · iintro !> %x %hx
        by_cases e : j = x
        · subst e; iunfold snapAvailR; iexact Hj
        · iapply Hr; ipureintro
          have := (GMap.mem_dom_list _ x).1 hx
          rw [GMap.lookup_insert_eq_iff] at this
          simp [e] at this
          exact (GMap.mem_dom_list A x).2 this
      imod mint_list γa L (A.insert j ()) $$ Ha Hr1 with ⟨%A', Ha', #Hr', %hA'⟩
      imodintro; iexists A'; iframe Ha' Hr'; ipureintro
      intro x; rw [hA']
      have hins : x ∈ (A.insert j ()).domList ↔ x ∈ A.domList ∨ x = j := by
        rw [GMap.mem_dom_list, GMap.mem_dom_list, GMap.lookup_insert_eq_iff]
        by_cases e : j = x
        · subst e; simp
        · simp [e, Ne.symm e]
      rw [hins]
      constructor
      · rintro ((h | rfl) | h)
        · exact .inl h
        · exact .inr List.mem_cons_self
        · exact .inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact .inl (.inl h)
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inl (.inr rfl)
          · exact .inr h

/-- **The restart's entry into arm `R`** (I-B, I-S; `bootstrap.go:73-76`: `Exist` true, `Unsaved` false). From the
member's half of the data directory at `d` with K1's slice `MOk C (αd d) L` at a committed bound (`MOk_of_NodeInv` of
the disk's node, `L` the WAL's records), the WAL store's mark and raft's handover (`RH`: on a restart raft's state
goes to the code with the facade's `proto` and to the WAL's live representation at `Open`'s handover, never into the
member invariant), arm `R` is allocated with a fresh code token and the crash handler's token `γt`; the member
invariant holds `L`'s receipts (they refute arm `U` at the crash). The WAL's open takes the records' certificates `SD`
from the data store's open, not receipts (ruling (B), ledger 2026-12-11, C9). -/
theorem memberR_alloc_restart (RH WH RU FU : IProp GF) (cl : Cluster) (id : w64) (γw γd : GName) (E : CoPset)
    (d : DA) (C : List K.P.Ent) (L : List Nat) (hM : MOk C (K.αd d) L) :
    ⊢ dataAbsU (GF := GF) γd (1 : Qp).half d -∗ K.Clb C -∗ WH -∗ RH ={E}=∗
      ∃ γc γt γa, memberInvU (GF := GF) K RH WH RU FU cl id γw γd γc γt γa ∗ token (GF := GF) γt := by
  iintro Hd #Hc Hwh Hrh
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Unit) with ⟨%γa, Ha⟩
  ihave #Hr0 : (□ ∀ k, ⌜k ∈ (∅ : GMap Nat Unit).domList⌝ → snapAvailR (GF := GF) γa k) $$ []
  · iintro !> %x %hx
    have := (GMap.mem_dom_list _ x).1 hx
    simp at this
  imod mint_list γa L ∅ $$ Ha Hr0 with ⟨%A, Ha, #Hr, %hA⟩
  imod token_alloc (GF := GF) with ⟨%γc, Hc'⟩
  imod token_alloc (GF := GF) with ⟨%γt, Ht⟩
  have hL : ∀ x, x ∈ A.domList ↔ x ∈ L := by
    intro x; rw [hA x]
    constructor
    · rintro (h | h)
      · have := (GMap.mem_dom_list _ x).1 h; simp at this
      · exact h
    · exact .inr
  imod inv_alloc memberUN E (iprop(
      (∃ (w : WalAbs) (d : DA) (C : List K.P.Ent), walAbsU γw (1 : Qp).half w ∗ dataAbsU γd qQ d ∗ K.Clb C ∗
        ⌜K.armU C w d⌝ ∗ ghostMapAuth γa 1 (∅ : GMap Nat Unit) ∗ FU ∗ (memberRaftU cl id ∗ RU)) ∨
      (∃ (d : DA) (A : GMap Nat Unit) (C : List K.P.Ent), dataAbsU γd (1 : Qp).half d ∗ ghostMapAuth γa 1 A ∗
        □ (∀ k, ⌜k ∈ A.domList⌝ → snapAvailR γa k) ∗ K.Clb C ∗ ⌜Perennial.EtcdGrove.Skel.Model.MOk C (K.αd d) A.domList⌝ ∗ WH ∗
        token (GF := GF) γc ∗ ((memberRaftU cl id ∗ RU) ∨ RH)) ∨
      (crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token (GF := GF) γt))) $$ [Hd Ha Hwh Hrh Hc'] with #Hinv
  · inext; iright; ileft; iexists d, A, C; iframe Hd Ha Hr Hc Hwh Hc'
    isplitr
    · ipureintro; exact MOk_sub (fun x hx => (hL x).1 hx) hM
    · iright; iexact Hrh
  imodintro
  iexists γc, γt, γa
  iframe Ht
  unfold memberInvU; iexact Hinv

end crash

end Skel
end etcd_dist
end EtcdGrove
end Perennial
