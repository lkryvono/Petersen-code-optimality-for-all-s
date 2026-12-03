import Subharmonic.CWDirectLocal6SosSym
import Subharmonic.CWDirectLocal6SosStd
import Subharmonic.CWDirectLocal6SosAlt
import Subharmonic.CWDirectLocal6GramSym
import Subharmonic.CWDirectLocal6GramStd
import Subharmonic.CWDirectLocal6GramAlt
import Subharmonic.CWDirectLocal6DiskEven
import Subharmonic.CWDirectLocal6DiskOdd

namespace Subharmonic.CWDirectLocal6
open CWPolynomial CWThreePoint CWFast

def S : Poly := sos_sym ++ sos_std ++ sos_alt ++ gram_sym ++ gram_std ++ gram_alt ++ disk_even ++ disk_odd

theorem S_nonneg {u v t : ℝ} (h : Physical u v t) : 0 ≤ eval S u v t := by
  simpa only [S, eval_append, add_assoc] using add_nonneg (sos_sym_nonneg h) (add_nonneg (sos_std_nonneg h) (add_nonneg (sos_alt_nonneg h) (add_nonneg (gram_sym_nonneg h) (add_nonneg (gram_std_nonneg h) (add_nonneg (gram_alt_nonneg h) (add_nonneg (disk_even_nonneg h) (disk_odd_nonneg h)))))))

end Subharmonic.CWDirectLocal6
