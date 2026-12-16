(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)
(*                      Evgeny Makarov, INRIA, 2007                     *)
(************************************************************************)

From Stdlib Require Import PeanoNat.
From Stdlib Require Import BinPos BinNat NArithRing.
From Stdlib Require Import Relation_Definitions.
From Stdlib Require Import Setoid.
From Stdlib Require Import Ring.
(*****)
From Stdlib Require Import Env.
From Stdlib Require Import EnvRing.
(*****)
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import OrderedRing.
From Stdlib Require Import Refl.
From Stdlib.micromega Require Import Tauto.

Set Implicit Arguments.

Import OrderedRingSyntax.

Section Micromega.

(* Assume we have a strict(ly?) ordered ring *)

Variable R : Type.
Variables rO rI : R.
Variables rplus rtimes rminus: R -> R -> R.
Variable ropp : R -> R.
Variables req rle rlt : R -> R -> Prop.

Variable sor : SOR rO rI rplus rtimes rminus ropp req rle rlt.

Notation "0" := rO.
Notation "1" := rI.
Notation "x + y" := (rplus x y).
Notation "x * y " := (rtimes x y).
Notation "x - y " := (rminus x y).
Notation "- x" := (ropp x).
Notation "x == y" := (req x y).
Notation "x ~= y" := (~ req x y).
Notation "x <= y" := (rle x y).
Notation "x < y" := (rlt x y).

(* Assume we have a type of coefficients C and a morphism from C to R *)

Variable C : Type.
Variables cO cI : C.
Variables cplus ctimes cminus: C -> C -> C.
Variable copp : C -> C.
Variables ceqb cleb : C -> C -> bool.
Variable phi : C -> R.

(* Power coefficients *)
Variable E : Type. (* the type of exponents *)
Variable pow_phi : N -> E.
Variable rpow : R -> E -> R.

Notation "[ x ]" := (phi x).
Notation "x [=] y" := (ceqb x y).
Notation "x [<=] y" := (cleb x y).

(* Let's collect all hypotheses in addition to the ordered ring axioms into
one structure *)

Record SORaddon := mk_SOR_addon {
  SORrm : ring_morph 0 1 rplus rtimes rminus ropp req cO cI cplus ctimes cminus copp ceqb phi;
  SORpower : power_theory rI rtimes req pow_phi rpow;
  SORcneqb_morph : forall x y : C, (x [=] y) = false -> [x] ~= [y];
  SORcleb_morph : forall x y : C, (x [<=] y) = true -> [x] <= [y]
}.

Variable addon : SORaddon.

Instance micomega_sor_setoid_relation : @RewriteRelation R req := {}.
Instance micomega_sor_setoid_Reflexive : @Reflexive R req := @Equivalence_Reflexive _ _ (SORsetoid sor).
Instance micomega_sor_setoid_Symmetric : @Symmetric R req := @Equivalence_Symmetric _ _ (SORsetoid sor).
Instance micomega_sor_setoid_Transitive : @Transitive R req := @Equivalence_Transitive _ _ (SORsetoid sor).
Instance micomega_sor_setoid : @Equivalence R req := {
  Equivalence_Reflexive := @Equivalence_Reflexive _ _ (SORsetoid sor);
  Equivalence_Symmetric := @Equivalence_Symmetric _ _ (SORsetoid sor);
  Equivalence_Transitive := @Equivalence_Transitive _ _ (SORsetoid sor) }.

Instance rplus_morph_Proper : Morphisms.Proper (req ==> req ==> req) rplus.
Proof.
exact (SORplus_wd sor).
Qed.
Definition rplus_morph :
  forall x y, req x y -> forall x0 y0, req x0 y0 -> req (rplus x x0) (rplus y y0) :=
  @Morphisms.proper_prf _ _ _ rplus_morph_Proper.
Instance rtimes_morph_Proper : Morphisms.Proper (req ==> req ==> req) rtimes.
Proof.
exact (SORtimes_wd sor).
Qed.
Definition rtimes_morph :
  forall x y, req x y -> forall x0 y0, req x0 y0 -> req (rtimes x x0) (rtimes y y0) :=
  @Morphisms.proper_prf _ _ _ rtimes_morph_Proper.
Instance ropp_morph_Proper : Morphisms.Proper (req ==> req) ropp.
Proof.
exact (SORopp_wd sor).
Qed.
Definition ropp_morph :
  forall x y, req x y -> req (ropp x) (ropp y) :=
  @Morphisms.proper_prf _ _ _ ropp_morph_Proper.
Instance rle_morph_Proper : Morphisms.Proper (req ==> req ==> iff) rle.
Proof.
  exact (SORle_wd sor).
Qed.
Definition rle_morph :
  forall x y, req x y -> forall x0 y0, req x0 y0 -> iff (rle x x0) (rle y y0) :=
  @Morphisms.proper_prf _ _ _ rle_morph_Proper.
Instance rlt_morph_Proper : Morphisms.Proper (req ==> req ==> iff) rlt.
Proof.
  exact (SORlt_wd sor).
Qed.
Definition rlt_morph :
  forall x y, req x y -> forall x0 y0, req x0 y0 -> iff (rlt x x0) (rlt y y0) :=
  @Morphisms.proper_prf _ _ _ rlt_morph_Proper.

Instance rminus_morph_Proper : Morphisms.Proper (req ==> req ==> req) rminus.
Proof.
  exact (rminus_morph sor). (* We already proved that minus is a morphism in OrderedRing.v *)
Qed.
Definition rminus_morph :
  forall x y, req x y -> forall x0 y0, req x0 y0 -> req (rminus x x0) (rminus y y0) :=
  @Morphisms.proper_prf _ _ _ rminus_morph_Proper.

#[local] Abbreviation cneqb := (cneqb ceqb).
#[local] Abbreviation cltb := (cltb ceqb cleb).

Notation "x [~=] y" := (cneqb x y).
Notation "x [<] y" := (cltb x y).

Ltac le_less := rewrite (Rle_lt_eq sor); left; try assumption.
Ltac le_equal := rewrite (Rle_lt_eq sor); right; try reflexivity; try assumption.
Ltac le_elim H := rewrite (Rle_lt_eq sor) in H; destruct H as [H | H].

Lemma cleb_sound : forall x y : C, (x [<=] y) = true -> [x] <= [y].
Proof.
  exact (SORcleb_morph addon).
Qed.

Lemma cneqb_sound : forall x y : C, (x [~=] y) = true -> [x] ~= [y].
Proof.
intros x y H1. apply (SORcneqb_morph addon). unfold cneqb, negb in H1.
destruct (ceqb x y); now try discriminate.
Qed.


Lemma cltb_sound : forall x y : C, (x [<] y) = true -> [x] < [y].
Proof.
intros x y H. unfold cltb in H. apply andb_prop in H. destruct H as [H1 H2].
apply cleb_sound in H1. apply cneqb_sound in H2. apply <- (Rlt_le_neq sor). now split.
Qed.

(* Begin Micromega *)

Definition PolC := Pol C. (* polynomials in generalized Horner form, defined in Ring_polynom or EnvRing *)
Definition PolEnv := Env R. (* For interpreting PolC *)
Definition eval_pol : PolEnv -> PolC -> R :=
   Pphi rplus rtimes phi.

#[local] Abbreviation NFormula := (NFormula C).

Definition eval_op1 (o : Op1) : R -> Prop :=
match o with
| Equal => fun x => x == 0
| NonEqual => fun x : R => x ~= 0
| Strict => fun x : R => 0 < x
| NonStrict => fun x : R => 0 <= x
end.

Definition eval_nformula (env : PolEnv) (f : NFormula) : Prop :=
let (p, op) := f in eval_op1 op (eval_pol env p).


(** Rule of "signs" for addition and multiplication.
   An arbitrary result is coded buy None. *)

Lemma OpMult_sound :
  forall (o o' om: Op1) (x y : R),
    eval_op1 o x -> eval_op1 o' y -> OpMult o o' = Some om -> eval_op1 om (x * y).
Proof.
unfold eval_op1; intros o; destruct o; simpl; intros o' om x y H1 H2 H3.
- (* x == 0 *)
  inversion H3. rewrite H1. now rewrite (Rtimes_0_l sor).
- (* x ~= 0 *)
  destruct o' ; inversion H3.
  + (* y == 0 *)
    rewrite H2. now rewrite (Rtimes_0_r sor).
- (* 0 < x *)
  destruct o' ; inversion H3.
  + (* y == 0 *)
    rewrite H2; now rewrite (Rtimes_0_r sor).
  + (* 0 < y *)
    now apply (Rtimes_pos_pos sor).
  + (* 0 <= y *)
    apply (Rtimes_nonneg_nonneg sor); [le_less | assumption].
- (* 0 <= x *)
  destruct o' ; inversion H3.
  + (* y == 0 *)
    rewrite H2; now rewrite (Rtimes_0_r sor).
  + (* 0 < y *)
    apply (Rtimes_nonneg_nonneg sor); [assumption | le_less ].
  + (* 0 <= y *)
    now apply (Rtimes_nonneg_nonneg sor).
Qed.

Lemma OpAdd_sound :
  forall (o o' oa : Op1) (e e' : R),
    eval_op1 o e -> eval_op1 o' e' -> OpAdd o o' = Some oa -> eval_op1 oa (e + e').
Proof.
unfold eval_op1; intros o; destruct o; simpl; intros o' oa e e' H1 H2 Hoa.
- (* e == 0 *)
  inversion Hoa as [H0]. rewrite <- H0.
  destruct o' ; rewrite H1 ; now rewrite  (Rplus_0_l sor).
- (* e ~= 0 *)
  destruct o'.
  + (* e' == 0 *)
    inversion Hoa.
    rewrite H2. now rewrite (Rplus_0_r sor).
  + (* e' ~= 0 *)
    discriminate.
  + (* 0 < e' *)
    discriminate.
  + (* 0 <= e' *)
    discriminate.
- (* 0 < e *)
  destruct o'.
  + (* e' == 0 *)
    inversion Hoa.
    rewrite H2.  now rewrite (Rplus_0_r sor).
  + (* e' ~= 0 *)
    discriminate.
  + (* 0 < e' *)
    inversion Hoa.
    now apply (Rplus_pos_pos sor).
  + (* 0 <= e' *)
    inversion Hoa.
    now apply (Rplus_pos_nonneg sor).
- (* 0 <= e *)
  destruct o'.
  + (* e' == 0 *)
    inversion Hoa.
    now rewrite H2, (Rplus_0_r sor).
  + (* e' ~= 0 *)
    discriminate.
    (* 0 < e' *)
  + inversion Hoa.
    now apply (Rplus_nonneg_pos sor).
  + (* 0 <= e' *)
    inversion Hoa.
    now apply (Rplus_nonneg_nonneg sor).
Qed.

#[local] Abbreviation Psatz := (Psatz C).

(** Given a list [l] of NFormula and an extended polynomial expression
   [e], if [eval_Psatz l e] succeeds (= Some f) then [f] is a
   logic consequence of the conjunction of the formulae in l.
   Moreover, the polynomial expression is obtained by replacing the (PsatzIn n)
   by the nth polynomial expression in [l] and the sign is computed by the "rule of sign" *)

Definition Rops_wd := mk_reqe (*rplus rtimes ropp req*)
                       (SORplus_wd sor)
                       (SORtimes_wd sor)
                       (SORopp_wd sor).

#[local] Abbreviation pexpr_times_nformula := (pexpr_times_nformula cO cI cplus ctimes ceqb).
#[local] Abbreviation nformula_times_nformula := (nformula_times_nformula cO cI cplus ctimes ceqb).
#[local] Abbreviation nformula_plus_nformula := (nformula_plus_nformula cO cplus ceqb).
#[local] Abbreviation eval_Psatz := (eval_Psatz cO cI cplus ctimes ceqb cleb).

Lemma pexpr_times_nformula_correct : forall (env: PolEnv) (e: PolC) (f f' : NFormula),
  eval_nformula env f -> pexpr_times_nformula e f = Some f' ->
   eval_nformula env f'.
Proof.
  unfold pexpr_times_nformula.
  intros env e f; destruct f as [? o].
  intros f' H H0. destruct o ; inversion H0 ; try discriminate.
  simpl in *.    unfold eval_pol in *.
  rewrite (Pmul_ok (SORsetoid sor) Rops_wd
    (Rth_ARth (SORsetoid sor) Rops_wd (SORrt sor))  (SORrm addon)).
  rewrite H. apply (Rtimes_0_r sor).
Qed.

Lemma nformula_times_nformula_correct : forall (env:PolEnv)
  (f1 f2 f : NFormula),
  eval_nformula env f1 -> eval_nformula env f2 ->
  nformula_times_nformula f1 f2 = Some f  ->
   eval_nformula env f.
Proof.
  unfold nformula_times_nformula.
  intros env f1 f2; destruct f1 as [? o]; destruct f2 as [? o0].
  case_eq (OpMult o o0) ; simpl ; try discriminate.
  intros o1 H ? H0 H1 H2. inversion H2 ; simpl.
  unfold eval_pol.
  destruct o1; simpl;
  rewrite (Pmul_ok (SORsetoid sor) Rops_wd
    (Rth_ARth (SORsetoid sor) Rops_wd (SORrt sor))  (SORrm addon));
  apply OpMult_sound with (3:= H);assumption.
Qed.

Lemma nformula_plus_nformula_correct : forall (env:PolEnv)
  (f1 f2 f : NFormula),
  eval_nformula env f1 -> eval_nformula env f2 ->
  nformula_plus_nformula f1 f2 = Some f  ->
   eval_nformula env f.
Proof.
  unfold nformula_plus_nformula.
  intros env f1 f2; destruct f1 as [? o] ; destruct f2 as [? o0].
  case_eq (OpAdd o o0) ; simpl ; try discriminate.
  intros o1 H ? H0 H1 H2. inversion H2 ; simpl.
  unfold eval_pol.
  destruct o1; simpl;
  rewrite (Padd_ok (SORsetoid sor) Rops_wd
    (Rth_ARth (SORsetoid sor) Rops_wd (SORrt sor))  (SORrm addon));
  apply OpAdd_sound with (3:= H);assumption.
Qed.

Lemma eval_Psatz_Sound :
  forall (l : list NFormula) (env : PolEnv),
    (forall (f : NFormula), In f l -> eval_nformula env f) ->
      forall (e : Psatz) (f : NFormula), eval_Psatz l e = Some f ->
        eval_nformula env f.
Proof.
  intros l env H e.
  revert l H.
  induction e as [e1 IHe1 e2 IHe2 | n|?|? e IHe|e1 IHe1 e2 IHe2|e1 IHe1 e2 IHe2|c|];
    simpl ; intros l IN f.
  - (* PsatzLet *)
    destruct (eval_Psatz l e1) as [f'|] eqn:EP; [|discriminate].
    apply IHe2. intros f2 [EQ |IN'].
    + subst.
      eapply IHe1; eauto.
    + eauto.
  - (* PsatzIn *)
  simpl ; intros H0.
  destruct (nth_in_or_default n l (Pc cO, Equal)) as [Hin|Heq].
  + (* index is in bounds *)
    apply IN. congruence.
  + (* index is out-of-bounds *)
    inversion H0.
    rewrite Heq. simpl.
    now apply  (morph0 (SORrm addon)).
  - (* PsatzSquare *)
    intros H0. inversion H0.
    simpl. unfold eval_pol.
    rewrite (Psquare_ok (SORsetoid sor) Rops_wd
                        (Rth_ARth (SORsetoid sor) Rops_wd (SORrt sor))  (SORrm addon));
      now apply (Rtimes_square_nonneg sor).
  - (* PsatzMulC *)
    case_eq  (eval_Psatz l e) ; simpl ; intros ? H0; [intros H1|].
    + apply IHe in H0.
      * apply pexpr_times_nformula_correct with (1:=H0) (2:= H1).
      * apply IN.
    + discriminate.
  - (* PsatzMulC *)
    simpl.
    case_eq (eval_Psatz l e1) ; simpl ; try discriminate.
    case_eq (eval_Psatz l e2) ; simpl ; try discriminate.
    intros n H0 n0 H1.
    apply IHe1 in H1; auto. apply IHe2 in H0; auto.
    apply (nformula_times_nformula_correct env n0 n); auto.
  - (* PsatzAdd *)
    simpl.
    case_eq (eval_Psatz l e1) ; simpl ; try discriminate.
    case_eq (eval_Psatz l e2) ; simpl ; try discriminate.
    intros n H0 n0 H1.
    apply IHe1 in H1; auto. apply IHe2 in H0; auto.
    apply (nformula_plus_nformula_correct env n0 n) ; assumption.
  - (* PsatzC *)
    simpl.
    case_eq (cO [<] c).
    + intros H0 H1.  inversion H1. simpl.
      rewrite <- (morph0 (SORrm addon)). now apply cltb_sound.
    + discriminate.
  - (* PsatzZ *)
    simpl. intros H0. inversion H0.
    simpl. apply  (morph0 (SORrm addon)).
Qed.

Fixpoint ge_bool (n m  : nat) : bool :=
 match n with
   | O   => match m with
            |  O => true
            | S _ => false
          end
   | S n  => match m with
               | O => true
               | S m => ge_bool n m
             end
   end.

Lemma ge_bool_cases : forall n m,
 (if ge_bool n m then n >= m else n < m)%nat.
Proof.
  intros n; induction n as [|n IHn];
   intros m; destruct m as [|m]; simpl; auto using Nat.le_add_r, Nat.le_0_l.
  specialize (IHn m). destruct (ge_bool); auto using le_n_S.
Qed.


Fixpoint xhyps_of_psatz (base:nat) (acc : list nat) (prf : Psatz)  : list nat :=
  match prf with
    | PsatzC _ | PsatzZ _ | PsatzSquare _ => acc
    | PsatzMulC _ prf => xhyps_of_psatz base acc prf
    | PsatzAdd e1 e2 | PsatzMulE e1 e2 => xhyps_of_psatz base (xhyps_of_psatz base acc e2) e1
    | PsatzIn _ n => if ge_bool n base then (n::acc) else acc
    | PsatzLet e1 e2 => xhyps_of_psatz base (xhyps_of_psatz (S base) acc e2) e1
  end.

Fixpoint nhyps_of_psatz (base:nat) (prf : Psatz) : list nat :=
  match prf with
    | PsatzC _ | PsatzZ _ | PsatzSquare _ => nil
    | PsatzMulC _ prf => nhyps_of_psatz base prf
    | PsatzAdd e1 e2 | PsatzMulE e1 e2 => nhyps_of_psatz base e1 ++ nhyps_of_psatz base e2
    | PsatzIn _ n => if ge_bool n base then (n::nil) else nil
    | PsatzLet e1 e2 => nhyps_of_psatz base e1 ++ nhyps_of_psatz (S base) e2
  end.


Fixpoint extract_hyps (l: list NFormula) (ln : list nat) : list NFormula  :=
  match ln with
    | nil => nil
    | n::ln => nth n l (Pc cO, Equal) :: extract_hyps l ln
  end.

Lemma extract_hyps_app : forall l ln1 ln2,
  extract_hyps l (ln1 ++ ln2) = (extract_hyps l ln1) ++ (extract_hyps l ln2).
Proof.
  intros l ln1; induction ln1 as [|? ln1 IHln1].
  - reflexivity.
  - simpl.
    intros.
    rewrite IHln1. reflexivity.
Qed.

Ltac inv H := inversion H ; try subst ; clear H.



(* roughly speaking, normalise_pexpr_correct is a proof of
  forall env p, eval_pexpr env p == eval_pol env (normalise_pexpr p) *)

(*****)
Definition paddC := PaddC cplus.
Definition psubC := PsubC cminus.

Definition PsubC_ok : forall c P env, eval_pol env (psubC  P c) == eval_pol env P - [c] :=
  let Rops_wd := mk_reqe (*rplus rtimes ropp req*)
                       (SORplus_wd sor)
                       (SORtimes_wd sor)
                       (SORopp_wd sor) in
                       PsubC_ok (SORsetoid sor) Rops_wd (Rth_ARth (SORsetoid sor) Rops_wd (SORrt sor))
                (SORrm addon).

Definition PaddC_ok : forall c P env, eval_pol env (paddC  P c) == eval_pol env P + [c] :=
  let Rops_wd := mk_reqe (*rplus rtimes ropp req*)
                       (SORplus_wd sor)
                       (SORtimes_wd sor)
                       (SORopp_wd sor) in
                       PaddC_ok (SORsetoid sor) Rops_wd (Rth_ARth (SORsetoid sor) Rops_wd (SORrt sor))
                (SORrm addon).

#[local] Abbreviation check_inconsistent := (check_inconsistent cO ceqb cleb).

Lemma check_inconsistent_sound :
  forall (p : PolC) (op : Op1),
    check_inconsistent (p, op) = true -> forall env, ~ eval_op1 op (eval_pol env p).
Proof.
intros p op H1 env. unfold check_inconsistent in H1.
destruct op; simpl ;
(*****)
destruct p ; simpl; try discriminate H1;
try rewrite <- (morph0 (SORrm addon)); trivial.
- now apply cneqb_sound.
- apply (morph_eq (SORrm addon)) in H1. congruence.
- apply cleb_sound in H1. now apply -> (Rle_ngt sor).
- apply cltb_sound in H1. now apply -> (Rlt_nge sor).
Qed.

#[local] Abbreviation check_normalised_formulas := (check_normalised_formulas cO cI cplus ctimes ceqb cleb).

Lemma checker_nf_sound :
  forall (l : list NFormula) (cm : Psatz),
    check_normalised_formulas l cm = true ->
      forall env : PolEnv, make_impl (eval_nformula env) l False.
Proof.
intros l cm H env.
unfold check_normalised_formulas in H.
revert H.
case_eq (eval_Psatz l cm) ; [|discriminate].
intros nf. intros H H0.
rewrite <- make_conj_impl. intro H1.
assert (H1' := make_conj_in _ _ H1).
assert (Hnf :=  @eval_Psatz_Sound  _ _  H1' _ _ H).
destruct nf.
apply (@check_inconsistent_sound _ _ H0 env Hnf).
Qed.

(** Normalisation of formulae **)

#[local] Abbreviation eval_op2 := (eval_op2
  isProp req (fun x y => ~ req x y) rle rlt).

Definition  eval_pexpr : PolEnv -> PExpr C -> R :=
 PEeval rO rI rplus rtimes rminus ropp pow_phi rpow phi (@Env.nth R).

#[local] Abbreviation eval_formula := (Feval rO rI rplus rtimes rminus ropp
  pow_phi rpow isProp req (fun x y => ~ req x y) rle rlt phi (@Env.nth R)).

(* We normalize Formulas by moving terms to one side *)

#[local] Abbreviation norm := (Pol_of_PExpr cO cI cplus ctimes cminus copp ceqb).
#[local] Abbreviation psub := (Psub cO cplus cminus copp ceqb).
#[local] Abbreviation padd := (Padd cO cplus ceqb).
#[local] Abbreviation pmul := (Pmul cO cI cplus ctimes ceqb).
#[local] Abbreviation popp := (Popp copp).
#[local] Abbreviation normalise := (normalise cO cI cplus ctimes cminus copp ceqb).

Definition negate (f : Formula C) : NFormula :=
let (lhs, op, rhs) := f in
  let lhs := norm lhs in
    let rhs := norm rhs in
      match op with
        | OpEq => (psub rhs lhs, NonEqual)
        | OpNEq => (psub rhs lhs, Equal)
        | OpLe => (psub lhs rhs, Strict) (* e <= e' == ~ e > e' *)
        | OpGe => (psub rhs lhs, Strict)
        | OpGt => (psub rhs lhs, NonStrict)
        | OpLt => (psub lhs rhs, NonStrict)
      end.

Lemma eval_pol_sub : forall env lhs rhs, eval_pol env (psub  lhs rhs) == eval_pol env lhs - eval_pol env rhs.
Proof.
  intros.
  apply (Psub_ok  (SORsetoid sor) Rops_wd
    (Rth_ARth (SORsetoid sor) Rops_wd (SORrt sor)) (SORrm addon)).
Qed.

Lemma eval_pol_add : forall env lhs rhs, eval_pol env (padd  lhs rhs) == eval_pol env lhs + eval_pol env rhs.
Proof.
  intros.
  apply (Padd_ok  (SORsetoid sor) Rops_wd
    (Rth_ARth (SORsetoid sor) Rops_wd (SORrt sor)) (SORrm addon)).
Qed.

Lemma eval_pol_mul : forall env lhs rhs, eval_pol env (pmul  lhs rhs) == eval_pol env lhs * eval_pol env rhs.
Proof.
  intros.
  apply (Pmul_ok  sor.(SORsetoid) Rops_wd
    (Rth_ARth (SORsetoid sor) Rops_wd sor.(SORrt)) addon.(SORrm)).
Qed.

Lemma eval_pol_opp : forall env e, eval_pol env (popp e) ==  - eval_pol env e.
Proof.
  intros.
  apply (Popp_ok  (SORsetoid sor) Rops_wd
    (Rth_ARth (SORsetoid sor) Rops_wd (SORrt sor)) (SORrm addon)).
Qed.


Lemma eval_pol_norm : forall env lhs, eval_pexpr env lhs == eval_pol env  (norm lhs).
Proof.
  intros.
  apply  (norm_aux_spec (SORsetoid sor) Rops_wd   (Rth_ARth (SORsetoid sor) Rops_wd (SORrt sor)) (SORrm addon) (SORpower addon) ).
Qed.


Theorem normalise_sound :
  forall (env : PolEnv) (f : Formula C),
    eval_formula env f <-> eval_nformula env (normalise f).
Proof.
intros env f; destruct f as [lhs op rhs]; simpl in *.
destruct op; simpl in *; rewrite eval_pol_sub ; rewrite <- eval_pol_norm ; rewrite <- eval_pol_norm.
- symmetry.
  now apply (Rminus_eq_0 sor).
- rewrite (Rminus_eq_0 sor).
  tauto.
- now apply (Rle_le_minus sor).
- now apply (Rle_le_minus sor).
- now apply (Rlt_lt_minus sor).
- now apply (Rlt_lt_minus sor).
Qed.

Theorem negate_correct :
  forall (env : PolEnv) (f : Formula C),
    eval_formula env f <-> ~ (eval_nformula env (negate f)).
Proof.
intros env f; destruct f as [lhs op rhs]; simpl.
destruct op; simpl in *; rewrite eval_pol_sub ; rewrite <- eval_pol_norm ; rewrite <- eval_pol_norm.
- symmetry. rewrite (Rminus_eq_0 sor).
split; intro H; [symmetry; now apply -> (Req_dne sor) | symmetry in H; now apply <- (Req_dne sor)].
- rewrite (Rminus_eq_0 sor). split; intro; now apply (Rneq_symm sor).
- rewrite <- (Rlt_lt_minus sor). now rewrite <- (Rle_ngt sor).
- rewrite <- (Rlt_lt_minus sor). now rewrite <- (Rle_ngt sor).
- rewrite <- (Rle_le_minus sor). now rewrite <- (Rlt_nge sor).
- rewrite <- (Rle_le_minus sor). now rewrite <- (Rlt_nge sor).
Qed.

(** Another normalisation - this is used for cnf conversion **)

#[local] Abbreviation xnormalise := (normalise_aux copp).
#[local] Abbreviation xnegate := (negate_aux copp).
#[local] Abbreviation cnf_of_list := (cnf_of_list cO ceqb cleb).

Add Ring SORRing : (SORrt sor).

Lemma cnf_of_list_correct :
  forall (T : Type) env l tg,
    eval_cnf (Annot:=T) eval_nformula env (cnf_of_list l tg) <->
    make_conj (fun x : NFormula => eval_nformula env x -> False) l.
Proof.
  unfold cnf_of_list.
  intros T env l tg.
  set (F := (fun (x : NFormula) (acc : list (list (NFormula * T))) =>
        if check_inconsistent x then acc else ((x, tg) :: nil) :: acc)).
  set (G := ((fun x : NFormula => eval_nformula env x -> False))).
  induction l as [|a l IHl].
  - compute.
    tauto.
  - rewrite make_conj_cons.
    simpl.
    unfold F at 1.
    destruct (check_inconsistent a) eqn:EQ.
    + rewrite IHl.
      unfold G.
      destruct a.
      specialize (check_inconsistent_sound _ _ EQ env).
      simpl.
      tauto.
    +
      rewrite <- eval_cnf_cons_iff.
      simpl.
      unfold eval_tt. simpl.
      rewrite IHl.
      unfold G at 2.
      tauto.
Qed.

#[local] Abbreviation cnf_normalise := (cnf_normalise cO cI cplus ctimes cminus copp ceqb cleb).
#[local] Abbreviation cnf_negate := (cnf_negate cO cI cplus ctimes cminus copp ceqb cleb).

Lemma eq0_cnf : forall x,
    (0 < x -> False) /\ (0 < - x -> False) <-> x == 0.
Proof.
  intros x; split ; intros H.
  +  apply (SORle_antisymm sor).
     * now rewrite (Rle_ngt sor).
     * rewrite (Rle_ngt sor).  rewrite (Rlt_lt_minus sor).
       setoid_replace (0 - x) with (-x) by ring.
       tauto.
  + split; intro H0.
      * rewrite (SORlt_le_neq sor) in H0.
        apply (proj2 H0).
        now rewrite H.
      * rewrite (SORlt_le_neq sor) in H0.
        apply (proj2 H0).
        rewrite H. ring.
Qed.

Lemma xnormalise_correct : forall env f,
    (make_conj (fun x => eval_nformula env x -> False) (xnormalise f)) <-> eval_nformula env f.
Proof.
  intros env f.
  destruct f as [e o]; destruct o eqn:Op; cbn - [psub];
    repeat rewrite eval_pol_sub; fold eval_pol; repeat rewrite eval_pol_Pc;
      repeat rewrite eval_pol_opp;
      generalize (eval_pol env e) as x; intro x.
  - apply eq0_cnf.
  - unfold not. tauto.
  - symmetry. rewrite (Rlt_nge sor).
    rewrite (Rle_le_minus sor).
    setoid_replace (0 - x) with (-x) by ring.
    tauto.
  - rewrite (Rle_ngt sor).
    symmetry.
    rewrite (Rlt_lt_minus sor).
    setoid_replace (0 - x) with (-x) by ring.
    tauto.
Qed.


Lemma xnegate_correct : forall env f,
    (make_conj (fun x => eval_nformula env x -> False) (xnegate f)) <-> ~ eval_nformula env f.
Proof.
  intros env f.
  destruct f as [e o]; destruct o eqn:Op; cbn - [psub];
    repeat rewrite eval_pol_sub; fold eval_pol; repeat rewrite eval_pol_Pc;
      repeat rewrite eval_pol_opp;
      generalize (eval_pol env e) as x; intro.
  - tauto.
  - rewrite eq0_cnf.
    rewrite (Req_dne sor).
    tauto.
  - tauto.
  - tauto.
Qed.


Lemma cnf_normalise_correct : forall (T : Type) env t tg, eval_cnf (Annot:=T) eval_nformula env (cnf_normalise t tg) <-> eval_formula env t.
Proof.
  intros T env t tg.
  unfold cnf_normalise.
  rewrite normalise_sound.
  generalize (normalise t) as f;intro f.
  destruct (check_inconsistent f) eqn:U.
  - destruct f as [e op].
    assert (US := check_inconsistent_sound _ _ U env).
    rewrite eval_cnf_ff.
    tauto.
  - intros. rewrite cnf_of_list_correct.
    now apply xnormalise_correct.
Qed.

Lemma cnf_negate_correct : forall (T : Type) env t (tg:T), eval_cnf eval_nformula env (cnf_negate t tg) <-> ~ eval_formula env t.
Proof.
  intros T env t tg.
  rewrite normalise_sound.
  unfold cnf_negate.
  generalize (normalise t) as f;intro f.
  destruct (check_inconsistent f) eqn:U.
  -
    destruct f as [e o].
    assert (US := check_inconsistent_sound _  _ U env).
    rewrite eval_cnf_tt.
    tauto.
  - rewrite cnf_of_list_correct.
    apply xnegate_correct.
Qed.

Lemma eval_nformula_dec : forall env d, (eval_nformula env d) \/ ~ (eval_nformula env d).
Proof.
  intros env d.
  destruct d as [p o]; simpl.
  generalize (eval_pol env p); intros r.
  destruct o ; simpl.
  - apply (Req_em sor r 0).
  - destruct (Req_em sor r 0) ; tauto.
  - rewrite <- (Rle_ngt sor r 0). generalize (Rle_gt_cases sor r 0). tauto.
  - rewrite <- (Rlt_nge sor r 0). generalize (Rle_gt_cases sor 0 r). tauto.
Qed.

(** Reverse transformation *)

Fixpoint xdenorm (jmp : positive) (p: Pol C) : PExpr C :=
  match p with
    | Pc c => PEc c
    | Pinj j p => xdenorm  (Pos.add j jmp ) p
    | PX p j q   => PEadd
      (PEmul (xdenorm jmp p) (PEpow (PEX _ jmp) (Npos j)))
      (xdenorm (Pos.succ jmp) q)
  end.

Lemma xdenorm_correct : forall p i env,
  eval_pol (jump i env) p == eval_pexpr env (xdenorm (Pos.succ i) p).
Proof.
  unfold eval_pol.
  intros p; induction p as [|? p IHp|p2 IHp1 ? p3 IHp2].
  - simpl. reflexivity.
  - (* Pinj *)
    simpl.
    intros.
    rewrite Pos.add_succ_r.
    rewrite <- IHp.
    symmetry.
    rewrite Pos.add_comm.
    rewrite Pjump_add. reflexivity.
  - (* PX *)
    simpl.
    intros.
    rewrite <- IHp1, <- IHp2.
    unfold Env.tail , Env.hd.
    rewrite <- Pjump_add.
    rewrite Pos.add_1_r.
    unfold Env.nth.
    unfold jump at 2.
    rewrite <- Pos.add_1_l.
    rewrite (rpow_pow_N (SORpower addon)).
    unfold pow_N. ring.
Qed.

Definition denorm := xdenorm xH.

Lemma denorm_correct : forall p env, eval_pol env p == eval_pexpr env (denorm p).
Proof.
  unfold denorm.
  intros p; induction p as [| |? IHp1 ? ? IHp2].
  - reflexivity.
  - simpl.
    rewrite Pos.add_1_r.
    apply xdenorm_correct.
  - simpl.
    intros.
    rewrite IHp1.
    unfold Env.tail.
    rewrite xdenorm_correct.
    change (Pos.succ xH) with 2%positive.
    rewrite (rpow_pow_N (SORpower addon)).
    simpl. reflexivity.
Qed.


(** Sometimes it is convenient to make a distinction between "syntactic" coefficients and "real"
coefficients that are used to actually compute *)



Variable S : Type.

Variable C_of_S : S -> C.

Variable phiS : S -> R.

Variable phi_C_of_S :   forall c,  phiS c =  phi (C_of_S c).

Definition eval_sexpr : PolEnv -> PExpr S -> R :=
  PEeval rO rI rplus rtimes rminus ropp pow_phi rpow phiS (@Env.nth R).

Definition eval_sformula (env : PolEnv) (f : Formula S) : Prop :=
  let (lhs, op, rhs) := f in
    (eval_op2 op) (eval_sexpr env lhs) (eval_sexpr env rhs).

Lemma eval_pexprSC : forall env s, eval_sexpr env s = eval_pexpr env (PEmap C_of_S s).
Proof.
  unfold eval_pexpr, eval_sexpr.
  intros env s;
   induction s as [| | | |? IHs1 ? IHs2|? IHs1 ? IHs2|? IHs1 ? IHs2|? IHs|? IHs ?];
   simpl ; try (rewrite IHs1 ; rewrite IHs2) ; try reflexivity.
  - apply phi_C_of_S.
  - rewrite IHs. reflexivity.
  - rewrite IHs. reflexivity.
Qed.

(** equality might be (too) strong *)
Lemma eval_formulaSC : forall env f, eval_sformula env f = eval_formula env (Fmap C_of_S f).
Proof.
  intros env f; destruct f.
  simpl.
  repeat rewrite eval_pexprSC.
  reflexivity.
Qed.




(** Some syntactic simplifications of expressions  *)


Definition simpl_cone (e:Psatz) : Psatz :=
  match e with
    | PsatzSquare t =>
                    match t with
                      | Pc c   => if ceqb cO c then PsatzZ _ else PsatzC (ctimes c c)
                      | _ => PsatzSquare t
                    end
    | PsatzMulE t1 t2 =>
      match t1 , t2 with
        | PsatzZ _    , _        => PsatzZ C
        |    _     , PsatzZ _    => PsatzZ C
        | PsatzC c ,  PsatzC c' => PsatzC (ctimes c c')
        | PsatzC p1 , PsatzMulE (PsatzC p2)  x => PsatzMulE (PsatzC (ctimes p1 p2)) x
        | PsatzC p1 , PsatzMulE x (PsatzC p2)  => PsatzMulE (PsatzC (ctimes p1 p2)) x
        | PsatzMulE (PsatzC p2)  x  , PsatzC p1   => PsatzMulE (PsatzC (ctimes p1 p2)) x
        | PsatzMulE x (PsatzC p2)   , PsatzC p1   => PsatzMulE (PsatzC (ctimes p1 p2)) x
        | PsatzC x   , PsatzAdd y z   => PsatzAdd (PsatzMulE (PsatzC x) y) (PsatzMulE (PsatzC x) z)
        | PsatzC c ,  _        => if ceqb cI c then t2 else PsatzMulE t1 t2
        | _ ,  PsatzC c        => if ceqb cI c then t1 else PsatzMulE t1 t2
        |     _     , _   => e
      end
    | PsatzAdd t1 t2 =>
      match t1 ,  t2 with
        | PsatzZ _   , x => x
        |   x     , PsatzZ _ => x
        |   x     , y   => PsatzAdd x y
      end
    |   _     => e
  end.




End Micromega.
Abbreviation norm := Pol_of_PExpr (only parsing).
Abbreviation psub := Psub (only parsing).
Abbreviation padd := Padd (only parsing).
Abbreviation pmul := Pmul (only parsing).
Abbreviation popp := Popp (only parsing).

Abbreviation eval_formula :=
  (fun rO rI add mul sub opp eqProp le lt phi pow_phi pow => Feval
     rO rI add mul sub opp pow_phi pow
     isProp eqProp (fun x y => ~ eqProp x y) le lt phi  (@Env.nth _)).

(* Local Variables: *)
(* coding: utf-8 *)
(* End: *)
