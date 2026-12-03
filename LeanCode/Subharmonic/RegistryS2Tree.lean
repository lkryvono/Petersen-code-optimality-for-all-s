module

public import Subharmonic.RegistryS2Data
public import S3N10.Tree
import CAP.Transport.Hex

/-! The original local Chebyshev coordinates are retained. The checker restricts
the Bernstein box to the capped support and reads the two original polynomials there. -/

@[expose] public section
namespace Subharmonic.RegistryS2
open S3N10 CAP.Bernstein N14.Box
set_option maxRecDepth 100000
set_option maxHeartbeats 0


noncomputable def X : ℕ := rootX (prefixBox prefixParams.pH) (narrow prefixParams prefixParams.aW prefixParams.r (kronH repriced prefixParams (repriced.pat 0)))

noncomputable def Y : ℕ := rootX (prefixBox prefixParams.pG) (narrow prefixParams prefixParams.aWG prefixParams.rG (kronG repriced prefixParams (repriced.pat 0)))

theorem sizes_checked : sizesOk repriced prefixParams (repriced.pat 0) = true := by decide +kernel

theorem rootH_checked : rootOk (prefixBox prefixParams.pH) (narrow prefixParams prefixParams.aW prefixParams.r (kronH repriced prefixParams (repriced.pat 0))) = true := by decide +kernel

theorem rootG_checked : rootOk (prefixBox prefixParams.pG) (narrow prefixParams prefixParams.aWG prefixParams.rG (kronG repriced prefixParams (repriced.pat 0))) = true := by decide +kernel

theorem fit_checked : treeFit prefixParams = true := by decide +kernel

theorem branch00 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(2,0), (1,0)] X) (walks prefixParams.pH [(2,0), (1,0)] [Y]) :=
  part_good prefixParams fit_checked [(2,0), (1,0)] _ X Y (by decide +kernel : partOk prefixParams [(2,0), (1,0)] (hex% "6da4d96db00024e49a9600032d8dddf1068320004ea5f12b10564541004ea5f12b105685205451") X Y = true)

theorem branch010000 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(1,0), (1,0), (2,0), (2,0), (2,1), (1,0)] X) (walks prefixParams.pH [(1,0), (1,0), (2,0), (2,0), (2,1), (1,0)] [Y]) :=
  part_good prefixParams fit_checked [(1,0), (1,0), (2,0), (2,0), (2,1), (1,0)] _ X Y (by decide +kernel : partOk prefixParams [(1,0), (1,0), (2,0), (2,0), (2,1), (1,0)] (hex% "13790779b4001ee85524a20060430c04a0645012248202da0a80ac5eb6d5e80a006d93cfd6a00085783cad10029605b1dd1803c2f68d6f1000476f34cbe0a800d8d3c89480093accbc141400c1885df5881018bec8e7ba205b001872ce482345800b07821bf1800da80cba7106882832280c35a38d6f054003bbdb006a80c60598c59c4024e49beb3401cad6ae78e004f3f4d00b1064503b5c05282a01176ebf7f90540a050") X Y = true)

theorem branch010001 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(1,1), (1,0), (2,0), (2,0), (2,1), (1,0)] X) (walks prefixParams.pH [(1,1), (1,0), (2,0), (2,0), (2,1), (1,0)] [Y]) :=
  part_good prefixParams fit_checked [(1,1), (1,0), (2,0), (2,0), (2,1), (1,0)] _ X Y (by decide +kernel : partOk prefixParams [(1,1), (1,0), (2,0), (2,0), (2,1), (1,0)] (hex% "50029ea4ac522140a45428a00a1cd2c7a4000c35c868e2001a7896b1a0285001e1532b96000e4e8fbd50002229ba83880912f816bf80024f9a2ed4004a6b8dab22000f86d04c2000fa9cafab102000a39e8f6440a029150") X Y = true)

theorem branch01000 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(1,0), (2,0), (2,0), (2,1), (1,0)] X) (walks prefixParams.pH [(1,0), (2,0), (2,0), (2,1), (1,0)] [Y]) :=
  split_walk prefixParams fit_checked 1 [(1,0), (2,0), (2,0), (2,1), (1,0)] X [Y] branch010000 branch010001

theorem branch01001 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(1,1), (2,0), (2,0), (2,1), (1,0)] X) (walks prefixParams.pH [(1,1), (2,0), (2,0), (2,1), (1,0)] [Y]) :=
  part_good prefixParams fit_checked [(1,1), (2,0), (2,0), (2,1), (1,0)] _ X Y (by decide +kernel : partOk prefixParams [(1,1), (2,0), (2,0), (2,1), (1,0)] (hex% "5") X Y = true)

theorem branch0100 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(2,0), (2,0), (2,1), (1,0)] X) (walks prefixParams.pH [(2,0), (2,0), (2,1), (1,0)] [Y]) :=
  split_walk prefixParams fit_checked 1 [(2,0), (2,0), (2,1), (1,0)] X [Y] branch01000 branch01001

theorem branch0101 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(2,1), (2,0), (2,1), (1,0)] X) (walks prefixParams.pH [(2,1), (2,0), (2,1), (1,0)] [Y]) :=
  part_good prefixParams fit_checked [(2,1), (2,0), (2,1), (1,0)] _ X Y (by decide +kernel : partOk prefixParams [(2,1), (2,0), (2,1), (1,0)] (hex% "30002cf6ecda0001f74135d080023991259034c8000963b0c300005e7a0818586990c9") X Y = true)

theorem branch010 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(2,0), (2,1), (1,0)] X) (walks prefixParams.pH [(2,0), (2,1), (1,0)] [Y]) :=
  split_walk prefixParams fit_checked 2 [(2,0), (2,1), (1,0)] X [Y] branch0100 branch0101

theorem branch011 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(2,1), (2,1), (1,0)] X) (walks prefixParams.pH [(2,1), (2,1), (1,0)] [Y]) :=
  part_good prefixParams fit_checked [(2,1), (2,1), (1,0)] _ X Y (by decide +kernel : partOk prefixParams [(2,1), (2,1), (1,0)] (hex% "db6434c9") X Y = true)

theorem branch01 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(2,1), (1,0)] X) (walks prefixParams.pH [(2,1), (1,0)] [Y]) :=
  split_walk prefixParams fit_checked 2 [(2,1), (1,0)] X [Y] branch010 branch011

theorem branch0 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(1,0)] X) (walks prefixParams.pH [(1,0)] [Y]) :=
  split_walk prefixParams fit_checked 2 [(1,0)] X [Y] branch00 branch01

theorem branch100000 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(2,0), (2,0), (1,0), (1,0), (2,0), (1,1)] X) (walks prefixParams.pH [(2,0), (2,0), (1,0), (1,0), (2,0), (1,1)] [Y]) :=
  part_good prefixParams fit_checked [(2,0), (2,0), (1,0), (1,0), (2,0), (1,1)] _ X Y (by decide +kernel : partOk prefixParams [(2,0), (2,0), (1,0), (1,0), (2,0), (1,1)] (hex% "13790779b4001ee85524a10060430c04a0685012248202da0a40ac5eb6d5e811006d93cfd6a00085783cad08029605b1dd1803c2f68d6f0800476f34cbe0a400d8d3c89480093accbc141400c1885df5842018bec8e7ba109b001872ce482329800b07821bf1800da80cba7086504434280c35a38d6f052003bbdb006a80c60598c59c2024e49beb3401cad6ae78e004f3f4d00b0868503b5c05282a01176ebf7f905211088") X Y = true)

theorem branch100001 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(2,1), (2,0), (1,0), (1,0), (2,0), (1,1)] X) (walks prefixParams.pH [(2,1), (2,0), (1,0), (1,0), (2,0), (1,1)] [Y]) :=
  part_good prefixParams fit_checked [(2,1), (2,0), (1,0), (1,0), (2,0), (1,1)] _ X Y (by decide +kernel : partOk prefixParams [(2,1), (2,0), (1,0), (1,0), (2,0), (1,1)] (hex% "50029ea4ac521140a85228a00a1cd2c7a4000c35c868e1001a7896b1a0445001e1532b96000e4e8fbd50002229ba83840912f816bf80024f9a2ed4004a6b8dab21000f86d04c2000fa9cafab084000a39e8f6421102a148") X Y = true)

theorem branch10000 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(2,0), (1,0), (1,0), (2,0), (1,1)] X) (walks prefixParams.pH [(2,0), (1,0), (1,0), (2,0), (1,1)] [Y]) :=
  split_walk prefixParams fit_checked 2 [(2,0), (1,0), (1,0), (2,0), (1,1)] X [Y] branch100000 branch100001

theorem branch10001 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(2,1), (1,0), (1,0), (2,0), (1,1)] X) (walks prefixParams.pH [(2,1), (1,0), (1,0), (2,0), (1,1)] [Y]) :=
  part_good prefixParams fit_checked [(2,1), (1,0), (1,0), (2,0), (1,1)] _ X Y (by decide +kernel : partOk prefixParams [(2,1), (1,0), (1,0), (2,0), (1,1)] (hex% "5") X Y = true)

theorem branch1000 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(1,0), (1,0), (2,0), (1,1)] X) (walks prefixParams.pH [(1,0), (1,0), (2,0), (1,1)] [Y]) :=
  split_walk prefixParams fit_checked 2 [(1,0), (1,0), (2,0), (1,1)] X [Y] branch10000 branch10001

theorem branch1001 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(1,1), (1,0), (2,0), (1,1)] X) (walks prefixParams.pH [(1,1), (1,0), (2,0), (1,1)] [Y]) :=
  part_good prefixParams fit_checked [(1,1), (1,0), (2,0), (1,1)] _ X Y (by decide +kernel : partOk prefixParams [(1,1), (1,0), (2,0), (1,1)] (hex% "30002cf6ecda0001f74135d100023991259032d0000963b0c300005e7a08189865a0d2") X Y = true)

theorem branch100 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(1,0), (2,0), (1,1)] X) (walks prefixParams.pH [(1,0), (2,0), (1,1)] [Y]) :=
  split_walk prefixParams fit_checked 1 [(1,0), (2,0), (1,1)] X [Y] branch1000 branch1001

theorem branch101 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(1,1), (2,0), (1,1)] X) (walks prefixParams.pH [(1,1), (2,0), (1,1)] [Y]) :=
  part_good prefixParams fit_checked [(1,1), (2,0), (1,1)] _ X Y (by decide +kernel : partOk prefixParams [(1,1), (2,0), (1,1)] (hex% "db6832d2") X Y = true)

theorem branch10 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(2,0), (1,1)] X) (walks prefixParams.pH [(2,0), (1,1)] [Y]) :=
  split_walk prefixParams fit_checked 1 [(2,0), (1,1)] X [Y] branch100 branch101

theorem branch11 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(2,1), (1,1)] X) (walks prefixParams.pH [(2,1), (1,1)] [Y]) :=
  part_good prefixParams fit_checked [(2,1), (1,1)] _ X Y (by decide +kernel : partOk prefixParams [(2,1), (1,1)] (hex% "3") X Y = true)

theorem branch1 : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [(1,1)] X) (walks prefixParams.pH [(1,1)] [Y]) :=
  split_walk prefixParams fit_checked 2 [(1,1)] X [Y] branch10 branch11

theorem branch : GoodT prefixParams.pH prefixParams.AG (walk prefixParams.pH [] X) (walks prefixParams.pH [] [Y]) :=
  split_walk prefixParams fit_checked 1 [] X [Y] branch0 branch1

end Subharmonic.RegistryS2
