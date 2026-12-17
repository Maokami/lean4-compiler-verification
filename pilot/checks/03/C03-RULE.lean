import Chapter03
namespace CheckC03Rule

open Chapter02
open Chapter03

example : Evaluates ρD (.add bigE (.lit A)) (.error dDB) := left_fail

example : Evaluates ρD (.add (.lit A) bigE) (.error dDB) := right_fail

end CheckC03Rule

#print axioms left_fail
#print axioms right_fail
