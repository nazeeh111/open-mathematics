import Prophet58.ChannelCurve

/-! An exact midpoint obstruction to choosing one common end of the
cell for two shifted middle ordinates. The data are spatial ordinates
in physical units at resolution six. -/
namespace Prophet58.Channel
noncomputable section
set_option maxHeartbeats 1200000

def exampleRow : Profile := fun i =>
  if i ≤ 1 then 0 else if i = 2 then 1/18 else ((3:ℝ)*i-7)/18

def shared (a b u v : ℝ) := max (a+u/2) (b-v/2)

def blendCell (i j : ℤ) (x y : ℝ) :=
  (2*piece exampleRow i x + piece exampleRow j y)/3

def blendSlope (i j : ℤ) (x y : ℝ) :=
  (2*grad exampleRow i x + grad exampleRow j y)/3

theorem common_middle_fails :
    let a := blendCell 1 2 (3/4) (1/4)
    let b := blendCell 2 3 (3/4) (1/4)
    let u := blendSlope 1 2 (3/4) (1/4)
    let v := blendSlope 2 3 (3/4) (1/4)
    let p := blendCell 2 2 (1/4) (3/4)
    p - quad a (shared a b u v) b (1/2) = 1/864 := by
  norm_num [blendCell,blendSlope,piece,grad,inc,exampleRow,shared,quad,max_def]

end
end Prophet58.Channel
