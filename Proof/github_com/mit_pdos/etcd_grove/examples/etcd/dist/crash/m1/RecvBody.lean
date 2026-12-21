/- Lean-first. Updates to the running store at receive (I-S). -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RecvDir
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataSnapOps

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Fs backend
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- I-S. Only the running store can coexist with the directory invariant.
Every earlier view has the full saved-index map authority, including when
the directory does not exist. -/
theorem recv_body_running (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) (n : Nat) (d : DA) (ph : BornPh)
    (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) (defrag : Bool) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ snapDirInvB (config.snapDirOf c.dd) c.γsd img Rm -∗ dataBodyB c eqD L γf g WLb n d ph defrag -∗
      |NC={⊤ \ ↑dataBN}=> (dataBodyB c eqD L γf g WLb n d ph defrag ∗
        ⌜match ph with | .running .. => True | _ => False⌝) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro #Hdir Hb Hnc
  classical
  by_cases hr : match ph with | .running .. => True | _ => False
  · imodintro
    iframe Hnc Hb
    ipureintro; exact hr
  ihave Hauth : ∃ E : GMap w64 Unit, ghostMapAuth c.γsd 1 E $$ [Hb]
  · cases ph
    case running => exact absurd True.intro hr
    case rest =>
      isimp only [dataBodyB] at Hb
      icases Hb with ⟨Hrest, -⟩
      iunfold restCB at Hrest
      icases Hrest with ⟨-, %R, %jd, %hd, %om, %os, %M, %E, -, -, -, -, -, Hraw, -⟩
      cases os with
      | none =>
        isimp only [orow] at Hraw
        icases Hraw with ⟨-, Ha, -⟩
        iexists ∅; iexact Ha
      | some s =>
        isimp only [orow] at Hraw
        icases Hraw with ⟨%u, %m, -, -, -, -, -, -, Hraw⟩
        iexists E
        iapply snapCrash.rawRow_auth $$ Hraw
    case ropen =>
      isimp only [dataBodyB] at Hb
      icases Hb with ⟨-, %R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %D, %M, %E, %γo, %γc, %nl,
          -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, Hraw, -⟩
      iexists E
      iapply recv_raw_auth _ _ _ _ _ _ _ $$ Hraw
    case ren =>
      isimp only [dataBodyB] at Hb
      icases Hb with ⟨%Dn, %Ds, -, %R, %jd, %jm, %js, %i0, %is, %hd, %hm, %xr, %er, %M, %E, %Dl, %k, %dq,
          -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, Hraw, -⟩
      iexists E
      iapply recv_raw_auth _ _ _ _ _ _ _ $$ Hraw
  icases Hauth with ⟨%E, Ha⟩
  imod recv_dir_excl _ _ _ _ E $$ Hdir Ha Hnc with ⟨-, Hfalse⟩
  iexfalso; iexact Hfalse

/-- I-S. A concurrent install keeps a registry pin for its file. -/
theorem recv_body_lent (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) (n : Nat) (d : DA) (ph : BornPh)
    (j : w64) (hx : ph.inst = some j) (hmiss : d.snaps !! uint.nat j = none) (defrag : Bool) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataBodyB c eqD L γf g WLb n d ph defrag ⊢ dataBodyB c eqD L γf g WLb n d ph defrag ∗
      ∃ V : backend.Data, imgPinB g j V := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  cases ph <;> simp only [BornPh.inst] at hx
  all_goals try contradiction
  subst_vars
  -- A pending rename would already have registered this index.
  by_cases hren : d.ren = none
  case neg =>
    simp only [dataBodyB]
    iintro ⟨%hf, -⟩
    have hok := hf.2.1
    simp only [runRenOk] at hok
    obtain ⟨he, hi⟩ := hok.resolve_left hren
    rw [he] at hi
    exact (hi hmiss).elim
  cases defrag
  case false =>
    simp only [dataBodyB, hren, runLendB, lendBB]
    iintro ⟨%hf, ⟨%R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %γt, %γk, %γl, %γh, %γc, %nl, %hr,
      HpR, Hcpy, H1, H2, H3, Hcd, Htd, Hcm, Hmr, Hsc, Hdbn, Hnl, Hpk, Hps, Htok, Htk, Hc1, Hc2, Hc3,
      ⟨%V, %js', %i, %h, %hcur, Hp, Hn, Hcr, Hf, #Hpin, #HtkImage⟩, Hfr, Hroot⟩, Hsn, Hfl⟩
    isplitr []
    · iframe Hsn Hfl
      isplitr; · ipureintro; exact hf
      iexists R, jd, jm, js, i0, hd, hm, hs, γt, γk, γl, γh, γc, nl
      iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hdbn Hnl Hpk Hps Htok Htk Hc1 Hc2 Hc3 Hfr Hroot
      isplitr; · ipureintro; exact hr
      iexists V, js', i, h
      iframe Hp Hn Hcr Hf Hpin HtkImage
      ipureintro; exact hcur
    · iexists V; iexact Hpin

  case true =>
    simp only [dataBodyB, hren, runLendB, lendBB]
    iintro ⟨%hf, ⟨%R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %γt, %γk, %γl, %γh, %γc, %nl, %hr,
      HpR, Hcpy, H1, H2, H3, Hcd, Htd, Hcm, Hmr, Hsc, Hdbn, Hnl, Hps, Htk, Hc1, Hc2, Hc3,
      ⟨%V, %js', %i, %h, %hcur, Hp, Hn, Hcr, Hf, #Hpin, #HtkImage⟩, Hfr, Hroot⟩, Hsn, Hfl⟩
    isplitr []
    · iframe Hsn Hfl
      isplitr; · ipureintro; exact hf
      iexists R, jd, jm, js, i0, hd, hm, hs, γt, γk, γl, γh, γc, nl
      iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hdbn Hnl Hps Htk Hc1 Hc2 Hc3 Hfr Hroot
      isplitr; · ipureintro; exact hr
      iexists V, js', i, h
      iframe Hp Hn Hcr Hf Hpin HtkImage
      ipureintro; exact hcur
    · iexists V; iexact Hpin

/-- I-S. Inserting a received image preserves every running resource.
Only a missing index needs a new image. -/
theorem recv_body_insert (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) (n : Nat) (d : DA) (ph : BornPh)
    (hr : match ph with | .running .. => True | _ => False) (j : w64) (V : backend.Data)
    (hj : d.snaps !! uint.nat j = none) (defrag : Bool) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ⊢ dataBodyB c eqD L γf g WLb n d ph defrag -∗ snapSaved c.γsd j -∗ imgPinB g j V -∗
      dataBodyB c eqD L γf g WLb n (daRecv (uint.nat j) V d) ph defrag := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  cases ph <;> try contradiction
  simp only [dataBodyB, daRecv]
  iintro ⟨%h, Hr, Hsn, Hfl⟩ #Hs #Hp
  have hkeep : ∀ x, runRenOk x d.ren (renImageB d.ren d.snaps) →
      renImageB d.ren (d.snaps.insert (uint.nat j) V) = renImageB d.ren d.snaps := by
    intro x hok
    cases he : d.ren with
    | none => rfl
    | some k =>
      rw [he] at hok
      have hk : d.snaps !! k ≠ none := by
        cases x <;> simp [runRenOk, renImageB] at hok
        exact hok.2
      change (d.snaps.insert (uint.nat j) V) !! k = d.snaps !! k
      rw [GMap.lookup_insert_ne _ _ (by intro hkj; cases hkj; exact hk hj)]
  rw [hkeep _ h.2.1]
  iframe Hr Hfl
  isplitr; · ipureintro; exact h
  iapply BigSepM.bigSepM_insert_delete.2
  isplitr
  · iexists j, V; iframe Hs Hp; ipureintro; exact ⟨rfl, fun _ h => h⟩
  have he : GMap.delete (uint.nat j) d.snaps = d.snaps := by
    apply GMap.ext_iff'.2
    intro t
    by_cases ht : t = uint.nat j
    · subst t; rw [GMap.lookup_delete, hj]
    · rw [GMap.lookup_delete_ne _ (Ne.symm ht)]
  have he2 : Iris.Std.delete d.snaps (uint.nat j) = d.snaps := he
  rw [he2]
  iexact Hsn

end Perennial.EtcdGrove.etcd_dist.Skel
