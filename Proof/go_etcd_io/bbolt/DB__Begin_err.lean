/-
The internal spec `DB.Begin_err.spec` and its proof (U5, `notes/bbolt-proof-plan.md`; design
§3.13): the logger (`dbFixed`'s), compared with `discardLogger`; if it is not, a debug line and a
deferred line of the outcome (`%v` of the error: `beginErr_fmtErrorOk`); then `beginRWTx` or the
pool-loan `beginTx`.
-/
module

public import Spec.go_etcd_io.bbolt.Api
public import Proof.errors.StorageError
public import Proof.go_etcd_io.bbolt.DB__beginTx
public import Proof.go_etcd_io.bbolt.DB__beginRWTx
public import Proof.go_etcd_io.bbolt.Mmap.Logger
public import Proof.go_etcd_io.bbolt.Mmap.LoggerNe
import all Spec.go_etcd_io.bbolt.Api

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt go_etcd_io.bbolt.internal.common
open _root_.Perennial.fmt

/- `DB.Begin_err.spec`: an internal helper spec (session S3f moved it out of `Spec/`): `DB.Begin.spec`
without the file extension's instance binder (a section variable here); `DB.Begin.wp_proof` is this
proof's instance. -/
section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- **The internal `DB.Begin`** (design §3.13, B1): `DB.Begin.spec`'s statement with
`storageErr err` in its error branch (every error it returns is an `errors.New` one:
`ErrDatabaseNotOpen`, `ErrInvalidMapping`, `ErrDatabaseReadOnly`), what `Open` needs to log a
failed `Begin` with `%v`; and (maintainer 12, item 6) `tx = nil` on an error (`beginTx` and
`beginRWTx` return `nil, err`; `Open` calls `tx.Commit()` only if `tx != nil`). The read post's synced mark is
`syncedB` (B9), which `DB.Begin.spec` seals as `boltSynced`. -/
abbrev DB.Begin_err.spec : Prop :=
  ∀ (nc : Bool) (db : Loc) (γ : BoltName) (w : Bool) (Q : Data × Nat → IProp GF) (q : Qp) (s m cl : Bool),
  {{ isBolt (GF := GF) db γ ∗
      (if w then iprop(boltWrM γ q s m ∗ (if cl then boltCloser γ else emp)) else iprop(levelTok γ.lvl ∗
        ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (q : Qp) (D : Data) (ν : Nat), boltStateV γ q D ν }> @ ⊤ \ ↑γ.ns, ∅
          <{ boltStateV γ q D ν, COMM Q' (D, ν) }>)) Q)) }}
    (App (Val (db @!! go.GoType.PointerType DB.ty @!! go!"Begin")) (Val #w))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
      (⌜err = GoInterface.nil⌝ ∗ txDB tx γ db ∗ ∃ D : Data,
        (if w then iprop(boltTx tx γ 1 (TxView.wr D) ∗ txWr tx γ q ∗ (if cl then boltCloser γ else emp))
         else iprop(boltTx tx γ 1 (TxView.ro D) ∗ ∃ ν, Q (D, ν) ∗ syncedB (bnsOf γ.gs γ.lvl) ν))) ∨
      (⌜err ≠ GoInterface.nil ∧ tx = null⌝ ∗ storageErr err ∗
        (if w then iprop(boltWr γ q s ∗ (if cl then boltCloser γ else emp) ∗
          ⌜q = 1 → m = true → cl = true → False⌝) else iprop(levelTok γ.lvl ∗
          ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (q : Qp) (D : Data) (ν : Nat), boltStateV γ q D ν }> @ ⊤ \ ↑γ.ns, ∅
            <{ boltStateV γ q D ν, COMM Q' (D, ν) }>)) Q))) }}

end spec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

omit package_sem in
/-- A reader's registration, out of its `rdTxK` (what `txDB` needs). -/
theorem rdTxK_reg (K : BC) (tx : Loc) (src : PairSrc) (q : Qp) (T : TxView) (v : View) :
    rdTxK (GF := GF) K tx src q T v ⊢ rdTxK K tx src q T v ∗
      ∃ r : TxReg, reg tx K.B r ∗ ⌜r.db = K.db⌝ := by
  unfold rdTxK
  iintro ⟨%r, %c, %mv, %k, %Hc, #Hreg, H⟩
  isplitl [H]
  · iexists r, c, mv, k; iframe Hreg H; ipureintro; exact Hc
  · iexists r; iframe Hreg; ipureintro; exact Hc.2.1

private instance BC_full_persistent_be (K : BC) : Persistent (K.full (GF := GF)) := by
  unfold BC.full isBoltP; infer_instance

omit package_sem in
/-- **A new pool-loan reader is a `boltTx`** of its database, and `txDB`. -/
theorem rdTxK_boltTx (K : BC) (tx : Loc) (T : TxView) (v : View) (hro : T.rw = false) :
    K.full (GF := GF) ∗ rdTxK K tx .loan 1 T v ⊢
      txDBDef K.B K.N tx K.db ∗ boltTxDef K.B K.N tx 1 T := by
  iintro ⟨#Hfull, Hrd⟩
  icases rdTxK_reg K tx .loan 1 T v $$ Hrd with ⟨Hrd, %r, #Hreg, %Hr⟩
  isplitl []
  · unfold txDBDef
    iexists r
    iframe Hreg
    isplitl []
    · unfold isBoltDef; iexists K.p, K.sp, K.t0; unfold BC.full; iexact Hfull
    · ipureintro; exact Hr
  iapply (boltTx_rdTx K.B K.N tx 1 T hro).2
  iexists K.db
  isplitl [Hrd]
  · iapply (rdTx_rdTxK K.B K.N tx .loan 1 T).2
    iexists K, v
    iframe Hrd
    ipureintro; exact ⟨rfl, rfl⟩
  · unfold isBoltDef; iexists K.p, K.sp, K.t0; unfold BC.full; iexact Hfull

omit hos package_sem in
/-- A `bool` is an argument `fmt` formats with no method. -/
private theorem logArgOk_bool [go.bool ↓u go.bool] (R : IProp GF) (v : w8) (b : Bool) :
    ⊢ logArgOk (GF := GF) R v (interface.mkOk go.bool #b) := by
  unfold interface.mkOk
  apply logArgOk_of_argWf
  have hb : ¬ _root_.Perennial.fmt.IsIntType go.bool := by
    simp [_root_.Perennial.fmt.IsIntType, go.bool, go.int, go.int64, go.int32, go.int16,
      go.int8, go.uint, go.uint64, go.uint32, go.uint16, go.uint8]
  refine ⟨fun h => absurd h (by simp [go.bool, go.string]), fun h => absurd h ?_,
    Or.inl (Or.inr (Or.inl rfl))⟩
  rintro (hi | ⟨hi, -⟩)
  · exact hb hi
  · rw [go.is_underlying] at hi; exact hb hi

/-- (2026-12-18, #92 landing 2a) The closer token, if lent, as its ghost (what `beginRWTx` takes) and the
rest (its half of the `path` field), given back with the ghost. -/
private theorem closer_split (γ : BoltName) (cl : Bool) :
    (if cl then boltCloser (GF := GF) γ else emp) ⊢
      (if cl then ghostVar (bnsOf γ.gs γ.lvl).clo 1 () else emp) ∗
      ((if cl then ghostVar (γ.gs.getD 22 default) 1 () else emp) -∗ (if cl then boltCloser γ else emp)) := by
  cases cl
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitr
    · iempintro
    iintro -; iempintro
  · simp only [↓reduceIte]
    unfold boltCloser
    simp only [bnsOf]
    iintro ⟨H1, H2⟩
    iframe H1
    iintro H1
    iframe H1 H2

private theorem beginErrVar_storage (a : Loc) (err : GoInterface) :
    go_etcd_io.bbolt.errors.bboltErrVar (GF := GF) a ⊢ a ↦□ err -∗ storageErr err := by
  unfold go_etcd_io.bbolt.errors.bboltErrVar
  iintro ⟨%e, #He, %hp, #Hf⟩ #Ha
  ihave %Heq := typedPointsto_agree_wand _ _ _ _ _ $$ He Ha
  subst Heq
  iapply storageErr_leaf e hp.1 hp.2 $$ Hf

private theorem beginErr_storage (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt.errors ∗ beginErr err ⊢ storageErr err := by
  unfold beginErr
  iintro ⟨#Hep, -, Hor⟩
  ihave #Hei : (go_etcd_io.bbolt.errors.bboltErrorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hep
  unfold go_etcd_io.bbolt.errors.bboltErrorsInit go_etcd_io.bbolt.errors.bboltErrorsVars
  icases Hei with ⟨%_, #-, %_, #H0, -, #H2, -, -, -, -, -, #H8, -⟩
  icases Hor with (#Ha | #Ha | #Ha)
  · iapply beginErrVar_storage $$ H0 Ha
  · iapply beginErrVar_storage $$ H2 Ha
  · iapply beginErrVar_storage $$ H8 Ha

theorem DB.Begin_err.wp_proof (wp_beginTx : DB.beginTx.spec (GF := GF) (hG := hG))
    (wp_beginRWTx : DB.beginRWTx.spec (GF := GF) (hG := hG)) :
    DB.Begin_err.spec (GF := GF) (hG := hG) := by
  intro nc db γ w Q q s m cl
  wp_start as ⟨#Hdb, Hpre⟩
  ihave #Hdb' : isBoltDef (bnsOf γ.gs γ.lvl) γ.ns db $$ []
  · unfold isBolt; iexact Hdb
  unfold isBoltDef
  icases Hdb' with ⟨%p, %sp, %t0, #HbP⟩
  ihave #Hcore' : isBoltCoreP (bnsOf γ.gs γ.lvl) γ.ns db p sp t0 $$ []
  · unfold isBoltP; icases HbP with ⟨$, -⟩
  unfold isBoltCoreP
  icases Hcore' with ⟨#Hdbl, #Ht0, %Ht0, #Hpkg, #Hos, #Hfix, -⟩
  ihave #Hfix' := Hfix
  iunfold dbFixed at Hfix'
  icases Hfix' with ⟨-, -, ⟨%lg, #Hlg, #Hlgok⟩, -⟩
  ihave %Hlgty := dbFixed_logPtrTyped _ _ db sp lg $$ Hfix Hlg
  wp_auto
  wp_bind (App (Val wrapDefer) _)
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply DB.Logger.wp_proof db lg Ht0.2.1 $$ []
  · iframe #; unfold dbLogger; iexact Hlgok
  try wp_auto
  wp_bind (App (Val (GoInstruction (Convert go.untypedBool go.bool))) _)
  wp_apply wp_logger_ne_discard lg Hlgty $$ [] as %bl -
  · iframe #; unfold dbLogger; iexact Hlgok
  ihave #HK : BC.full (GF := GF) ⟨bnsOf γ.gs γ.lvl, γ.ns, db, p, sp, t0⟩ $$ []
  · unfold BC.full; iexact HbP
  ihave #Hep : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt.errors $$ []
  · iPkgInit
  unfold boltStateV txDB boltTx boltWr boltWrM txWr
  cases bl
  · -- the logger is `discardLogger`: no logging
    wp_auto
    cases w
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hpre with ⟨Htt, Hau⟩
      try wp_auto
      wp_apply wp_beginTx nc ⟨bnsOf γ.gs γ.lvl, γ.ns, db, p, sp, t0⟩ Q $$ [Htt Hau] as %tx %err Hpost
      · iframe #; iframe
      try wp_auto
      iapply HΦ
      icases Hpost with (⟨%He, %b, %C, Hrd, HQ, #Hsy⟩ | ⟨%Htx, #Herr, Htt, Hau⟩)
      · ileft
        icases rdTxK_boltTx _ tx (TxView.ro (treeData C)) _ rfl $$ [Hrd] with ⟨#Hd, Ht⟩
        · iframe #; iframe
        isplitr
        · ipureintro; exact He
        iframe Hd
        iexists treeData C
        try simp only [Bool.false_eq_true, ↓reduceIte]
        iframe Ht
        iexists C.txid
        iframe HQ Hsy
      · iright
        ihave #Hfe := beginErr_storage err $$ [Hep Herr]
        · iframe #
        unfold beginErr
        icases Herr with ⟨%Hne, -⟩
        isplitr
        · ipureintro; exact ⟨Hne, Htx⟩
        iframe
        try iexact Hfe
        all_goals try (iframe #; ipureintro; exact Hnm)
    · simp only [↓reduceIte]
      try wp_auto
      icases Hpre with ⟨Hwr0, Hcl0⟩
      icases closer_split γ cl $$ Hcl0 with ⟨Hcl0, Hback⟩
      wp_apply wp_beginRWTx ⟨bnsOf γ.gs γ.lvl, γ.ns, db, p, sp, t0⟩ q s m cl $$ [Hwr0 Hcl0] as %tx %err Hpost
      · iframe #; iframe
      try wp_auto
      iapply HΦ
      icases Hpost with (⟨%He, Hcl, #Hd, #Hw, %D, Ht⟩ | ⟨%Htx, #Herr, Hpre, Hcl, %Hnm⟩) <;>
        (ihave Hcl := Hback $$ [Hcl]; iexact Hcl)
      · ileft
        isplitr
        · ipureintro; exact He
        iframe Hd
        iexists D; iframe; iframe Hw
      · iright
        ihave #Hfe := beginErr_storage err $$ [Hep Herr]
        · iframe #
        unfold beginErr
        icases Herr with ⟨%Hne, -⟩
        isplitr
        · ipureintro; exact ⟨Hne, Htx⟩
        iframe
        try iexact Hfe
        all_goals try (iframe #; ipureintro; exact Hnm)
  · -- not `discardLogger`: a debug line now, a line of the outcome deferred
    cases lg with
    | nil => iexfalso; unfold dbLogger boltLogger; iexact Hlgok
    | ok li =>
    ihave #Hlgok' : boltLogger (GF := GF) (.ok li) $$ []
    · unfold dbLogger; iexact Hlgok
    iclear Hlgok
    irename Hlgok' => Hlgok
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    try wp_auto
    wp_apply wp_boltLog li _ _ [W8 116] _ [interface.mkOk go.bool #w] _ iprop(True) _ (by decide) (by decide) rfl
      $$ Hlgok [Hsl] [] [] as Hsl -
    · iframe
    · try simp only [List.zip_cons_cons, List.zip_nil_left, BigSepL.bigSepL_cons, BigSepL.bigSepL_nil]
      isplitl
      · iapply logArgOk_bool
      · iempintro
    try wp_auto
    cases w
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hpre with ⟨Htt, Hau⟩
      try wp_auto
      wp_apply wp_beginTx nc ⟨bnsOf γ.gs γ.lvl, γ.ns, db, p, sp, t0⟩ Q $$ [Htt Hau] as %tx %err Hpost
      · iframe #; iframe
      try wp_auto
      icases Hpost with (⟨%He, %b, %C, Hrd, HQ, #Hsy⟩ | ⟨%Htx, #Herr, Htt, Hau⟩)
      · -- success: the debug line
        subst He
        wp_auto
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %sl2 ⟨Hsl2, -⟩
        try wp_auto
        wp_apply wp_boltLog li _ _ [W8 116] _ [interface.mkOk go.bool #false] _ iprop(True) _ (by decide) (by decide) rfl
          $$ Hlgok [Hsl2] [] [] as Hsl2 -
        · iframe
        · try simp only [List.zip_cons_cons, List.zip_nil_left, BigSepL.bigSepL_cons, BigSepL.bigSepL_nil]
          isplitl
          · iapply logArgOk_bool
          · iempintro
        try wp_auto
        iapply HΦ
        ileft
        icases rdTxK_boltTx _ tx (TxView.ro (treeData C)) _ rfl $$ [Hrd] with ⟨#Hd, Ht⟩
        · iframe #; iframe
        isplitr
        · ipureintro; rfl
        iframe Hd
        iexists treeData C
        try simp only [Bool.false_eq_true, ↓reduceIte]
        iframe Ht
        iexists C.txid
        iframe HQ Hsy
      · -- an error: the error line
        ihave #Hfe := beginErr_storage err $$ [Hep Herr]
        · iframe #
        unfold beginErr
        icases Herr with ⟨%Hne, -⟩
        obtain ⟨ii, rfl⟩ : ∃ ii, err = GoInterface.ok ii := by
          cases err with
          | nil => exact absurd rfl Hne
          | ok ii => exact ⟨ii, rfl⟩
        wp_auto
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %sl2 ⟨Hsl2, -⟩
        try wp_auto
        simp only [show sint.nat (W64 (0 + 1)) = 1 from rfl, List.set_cons_succ, List.set_cons_zero]
        wp_apply wp_boltLog li _ _ [W8 116, W8 118] _ [interface.mkOk go.bool #false, GoInterface.ok ii] _ iprop(True) _ (by decide) (by decide) rfl
          $$ Hlgok [Hsl2] [] [] as Hsl2 -
        · iframe
        · try simp only [List.zip_cons_cons, List.zip_nil_left, BigSepL.bigSepL_cons, BigSepL.bigSepL_nil]
          isplitl []
          · iapply logArgOk_bool
          isplitl []
          · iapply logArgOk_of_fmtErrorOk _ _ (by simp [methodVerbs]) (GoInterface.ok ii)
            iapply storageErr_fmt _ $$ Hfe
          · iempintro
        try wp_auto
        iapply HΦ
        iright
        isplitr
        · ipureintro; exact ⟨Hne, Htx⟩
        iframe
        try iexact Hfe
        all_goals try (iframe #; ipureintro; exact Hnm)
    · simp only [↓reduceIte]
      try wp_auto
      icases Hpre with ⟨Hwr0, Hcl0⟩
      icases closer_split γ cl $$ Hcl0 with ⟨Hcl0, Hback⟩
      wp_apply wp_beginRWTx ⟨bnsOf γ.gs γ.lvl, γ.ns, db, p, sp, t0⟩ q s m cl $$ [Hwr0 Hcl0] as %tx %err Hpost
      · iframe #; iframe
      try wp_auto
      icases Hpost with (⟨%He, Hcl, #Hd, #Hw, %D, Ht⟩ | ⟨%Htx, #Herr, Hpre, Hcl, %Hnm⟩) <;>
        (ihave Hcl := Hback $$ [Hcl]; iexact Hcl)
      · -- success: the debug line
        subst He
        wp_auto
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %sl2 ⟨Hsl2, -⟩
        try wp_auto
        wp_apply wp_boltLog li _ _ [W8 116] _ [interface.mkOk go.bool #true] _ iprop(True) _ (by decide) (by decide) rfl
          $$ Hlgok [Hsl2] [] [] as Hsl2 -
        · iframe
        · try simp only [List.zip_cons_cons, List.zip_nil_left, BigSepL.bigSepL_cons, BigSepL.bigSepL_nil]
          isplitl
          · iapply logArgOk_bool
          · iempintro
        try wp_auto
        iapply HΦ
        ileft
        isplitr
        · ipureintro; rfl
        iframe Hd
        iexists D; iframe; iframe Hw
      · -- an error: the error line
        ihave #Hfe := beginErr_storage err $$ [Hep Herr]
        · iframe #
        unfold beginErr
        icases Herr with ⟨%Hne, -⟩
        obtain ⟨ii, rfl⟩ : ∃ ii, err = GoInterface.ok ii := by
          cases err with
          | nil => exact absurd rfl Hne
          | ok ii => exact ⟨ii, rfl⟩
        wp_auto
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %sl2 ⟨Hsl2, -⟩
        try wp_auto
        simp only [show sint.nat (W64 (0 + 1)) = 1 from rfl, List.set_cons_succ, List.set_cons_zero]
        wp_apply wp_boltLog li _ _ [W8 116, W8 118] _ [interface.mkOk go.bool #true, GoInterface.ok ii] _ iprop(True) _ (by decide) (by decide) rfl
          $$ Hlgok [Hsl2] [] [] as Hsl2 -
        · iframe
        · try simp only [List.zip_cons_cons, List.zip_nil_left, BigSepL.bigSepL_cons, BigSepL.bigSepL_nil]
          isplitl []
          · iapply logArgOk_bool
          isplitl []
          · iapply logArgOk_of_fmtErrorOk _ _ (by simp [methodVerbs]) (GoInterface.ok ii)
            iapply storageErr_fmt _ $$ Hfe
          · iempintro
        try wp_auto
        iapply HΦ
        iright
        isplitr
        · ipureintro; exact ⟨Hne, Htx⟩
        iframe
        try iexact Hfe
        all_goals try (iframe #; ipureintro; exact Hnm)

end proof

end bbolt
end EtcdGrove
end Perennial
