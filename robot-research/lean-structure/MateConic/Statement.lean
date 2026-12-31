import LinkedWings.Statement

/-!
# The conic traced by the perpendicular mates: definitions (math-model 072k)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.  No Kochen-Specker system occurs here.

From `LinkedWings` (072i), for a subfield `K` of the real numbers and a basis `b` with inner products in `K` (`GramIn K b`):
`Unknown K b p` (a ray outside `K`); `Mark K b p` (a ray outside `K` in a plane over `K`); `Base x u v` (three right angles);
`Mate K b u u'` (`u' ≠ 0` is at a right angle to `u`, and both lie in a plane over `K`);
`DegreeAtMost K b n C` (the field generated over `K` by the coordinate ratios of all rays of `C` has finite degree, at most `n`);
`OneRoot K b n C` (this field is `K(t)`, `t` outside `K` a root of a polynomial over `K` of degree at most `n`).

The text also says that all rays are distinct.  That is not needed and is not part of the definitions.
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations OneOffPlanes LinkedWings

namespace MateConic

/-- **Section 1.**  `x,u,v` is a base and `z` is at a right angle to `x`; `u,v,z` are marks; the mate `u'` of `u` is at a right angle to the mate `z'`
of `z`. -/
structure SameBase (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (x u v z u' z' : E) : Prop where
  x_unknown : Unknown K b x
  u_mark : Mark K b u
  v_mark : Mark K b v
  z_mark : Mark K b z
  base : Base x u v
  xz : ⟪x, z⟫_ℝ = 0
  u_mate : Mate K b u u'
  z_mate : Mate K b z z'
  contact : ⟪u', z'⟫_ℝ = 0

/-- **Section 2.**  `x,u,v` and `y,p,q` are bases; `u,v,p,q` are marks; `y` is at a right angle to the mates `u'`, `v'` of `u` and `v`. -/
structure OtherBase (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (x u v y p q u' v' : E) : Prop where
  x_unknown : Unknown K b x
  y_unknown : Unknown K b y
  u_mark : Mark K b u
  v_mark : Mark K b v
  p_mark : Mark K b p
  q_mark : Mark K b q
  base : Base x u v
  base' : Base y p q
  u_mate : Mate K b u u'
  v_mate : Mate K b v v'
  yu : ⟪y, u'⟫_ℝ = 0
  yv : ⟪y, v'⟫_ℝ = 0

end MateConic
