import Boyle.Main
import Boyle.ErgPos

#print axioms Boyle.boyleClaim
#print axioms Boyle.boylePosEntClaim

/-- The proved theorem has exactly the frozen statement. -/
example : Boyle.BoylePosEntClaim := Boyle.boylePosEntClaim
