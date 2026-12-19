"""Recheck the Vojta and abc dependencies and Erdős 409 application modules from source."""
import argparse
import concurrent.futures as cf
import functools
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile

BASE = Path(__file__).resolve().parent
APPLICATIONS = ["SigmaVojtaAll", "SigmaVojtaContinuation", "SigmaVojtaOrbit", "SigmaUltralogAll", "SigmaUltralogRecurrence", "SigmaFrequentBasePure", "SigmaFrequentBaseAll", "SigmaDominant", "SigmaStretchAll", "SigmaPulseWords", "SigmaSquareOrbit", "SigmaPulseAll", "SigmaProperAll", "SigmaFrequentBaseWindows", "SigmaUltralogAffineAll", "SigmaUltralogCatalogAll", "SigmaRatioAll", "SigmaCubicsAll", "SigmaRankAll", "SigmaExtensionAll", "SigmaPeriodAll", "SigmaSumAll", "SigmaBlocksAll", "SigmaLinearAll", "SigmaShapeAll", "SigmaPencilAll", "SigmaRankOneAll", "SigmaFlatAll", "SigmaGraphAll", "SigmaArcAll", "SigmaCurveAll", "SigmaStretchMinAll", "SigmaMinLinkAll", "SigmaThreeMinAll", "SigmaProgressionAll", "SigmaPairTarget", "SigmaSieveAll", "SigmaSkewAll", "SigmaDriftAll", "SigmaPolyGraphAll", "SigmaRaysAll", "SigmaForkAll", "SigmaNearAll", "SigmaMovingAll", "SigmaSlabAll", "SigmaTurningAll", "SigmaAtlasAll", "SigmaContinuationAll", "SigmaRigidPathsAll", "SigmaDyadicAll", "SigmaLatticeAll", "SigmaShapeBoundsAll", "SigmaIntegralPathsAll", "SigmaSmallStepsAll", "SigmaLocalShapeAll", "SigmaSafeSamplesAll", "SigmaTranslatedAll", "SigmaLongPathsAll", "SigmaLastRowsAll", "SigmaShiftsAll", "SigmaLocalLiftAll", "SigmaShortStartAll", "SigmaPrefixListAll", "SigmaStateLiftAll", "SigmaStateListAll", "SigmaQuarticAll", "SigmaQuarticLiftAll", "SigmaQuarticWindowsAll", "SigmaQuarticStepAll", "SigmaLeadChoicesAll", "SigmaQuarticBudgetAll", "SigmaQuarticListAll", "SigmaShortProgressionAll", "SigmaQuinticOffsetsAll", "SigmaRationalMeshAll", "SigmaRationalReturnAll", "SigmaUniformMarksAll", "SigmaVisitCountsAll", "SigmaPlaneVisitsAll", "SigmaFibresAll", "SigmaParallelGapsAll", "SigmaTwoDirectionsAll", "SigmaObserverAll", "SigmaGridCurveAll", "SigmaArmsAll", "SigmaReturnsAll", "SigmaSplitModuliAll", "SigmaSkipCurveAll", "SigmaSeparatedAll", "SigmaDebtAll", "SigmaCollisionAll", "SigmaSkippingAll", "SigmaRepeatVisitsAll", "SigmaTangentAll", "SigmaWeightAll", "SigmaSpectrumAll", "SigmaJacobianPlaneAll", "SigmaLookupAll", "SigmaGenericPairAll", "SigmaDenominatorsAll", "SigmaBracketBoundAll", "SigmaDenseAll", "SigmaCopiesAll", "SigmaExcessAll", "SigmaSharedBoundAll", "SigmaSharedFrameAll", "SigmaSaturationAll", "SigmaTwoPartialsAll", "SigmaJacobianClosureAll", "SigmaTripleDensityAll", "SigmaVolumeTestAll", "SigmaVolumeModelAll", "SigmaRelativeBudgetAll", "SigmaTripleChartsAll", "SigmaFourthAxisAll", "SigmaFourRelationAll", "SigmaAddCoordinateAll", "SigmaIntersectionAll", "SigmaPullbackAll", "SigmaDirectionsAll", "SigmaGradeRingAll", "SigmaPrimeResidueAll", "SigmaResidueTestAll", "SigmaPrimeFaceAll", "SigmaResidueCountAll", "SigmaNormalizedAll", "SigmaFirstFrameAll", "SigmaSmallFieldAll", "SigmaResidueRatioAll", "SigmaResidualSlopesAll", "SigmaMovingSpaceAll", "SigmaPoissonAll", "SigmaNoTranslationAll", "SigmaConstantFieldAll", "SigmaScalingAll", "SigmaDivergenceAll", "SigmaVolumeTraceAll", "SigmaNoFramesAll", "SigmaFrameSampleAll", "SigmaCubicDensityAll", "SigmaCubicFamilyAll", "SigmaSupercubicAll", "SigmaLogFamily", "SigmaLogUniform", "SigmaLogGrowth", "SigmaLogOrbit", "SigmaStripLoss", "SigmaStripFields", "SigmaStripArm", "SigmaStripWindow", "SigmaStripLabels", "SigmaStripFree", "SigmaStripSelect", "SigmaStripFilter", "SigmaStripWidths", "SigmaStripDirection", "SigmaStripTrail", "SigmaStripStep", "SigmaStripScore", "SigmaStripBudget", "SigmaStripExtend", "SigmaStripDebit", "SigmaStripExcess", "SigmaStripTransfer", "SigmaStripEliminate", "SigmaStripPartial", "SigmaStripSample", "SigmaStripAxes", "SigmaStripFrames", "SigmaStripCover", "SigmaStripIdeal", "SigmaStripUncovered", "SigmaStripFailure", "SigmaStripSystem", "SigmaStripAllChains", "SigmaStripUniform", "SigmaStripHeight", "SigmaCrossObservation", "SigmaCrossPlane", "SigmaCrossTriple", "SigmaCrossStack", "SigmaCrossChannels", "SigmaCrossDirection", "SigmaCrossAxes", "SigmaCrossFrames", "SigmaLocalUnits", "SigmaLocalRemainder", "SigmaLocalAffine", "SigmaLocalValues", "SigmaLocalBlock", "SigmaNewton", "SigmaNewtonLift", "SigmaNewtonTrace", "SigmaNewtonGrid", "SigmaNewtonTransition", "SigmaSparseLabels", "SigmaSparseStart", "SigmaSparseProbes", "SigmaSparsePartition", "SigmaSparseCoefficients", "SigmaSparseSimple", "SigmaSparseRoots", "SigmaSparseTrace", "SigmaSparseScales", "SigmaSparseCount", "SigmaSparsePrime", "SigmaSparseGap", "SigmaSparsePacket", "SigmaSparseDiagonal", "SigmaSparseBreadth", "SigmaSparseVisit", "SigmaPowerFamily", "SigmaPowerScale", "SigmaPowerGrowth", "SigmaPowerOrbit", "SigmaShiftPole", "SigmaShiftTransfer", "SigmaShiftJet", "SigmaShiftConstant", "SigmaShiftUnique", "SigmaShiftNormal", "SigmaShiftTriple", "SigmaRunEquation", "SigmaRunLifts", "SigmaRunFree", "SigmaRunSample", "SigmaRunPosition", "SigmaRunAffine", "SigmaRunPattern", "SigmaRunCount", "SigmaRunColors", "SigmaRunBases", "SigmaRunTemplates", "SigmaRunSeeds", "SigmaPowerLower", "SigmaPowerShift", "SigmaPowerColumn", "SigmaPowerBack", "SigmaPowerStarts", "SigmaPowerPacking", "SigmaPowerDifferences", "SigmaPaintColumns", "SigmaPaintEven", "SigmaPaintMove", "SigmaPaintVolume", "SigmaPaintBalance", "SigmaPaintTransfer", "SigmaPaintPalette", "SigmaPaintMonomials", "SigmaPaintRank", "SigmaPaintDefect", "SigmaPaintSelect", "SigmaPaintPack", "SigmaPaintHull", "SigmaPaintLoss", "SigmaPaintCompress", "SigmaHashCentered", "SigmaHashVariance", "SigmaHashAverage", "SigmaHashScale", "SigmaHashChoose", "SigmaHashAffine", "SigmaHashPivot", "SigmaHashSlice", "SigmaHashLift", "SigmaHashPrimeCount", "SigmaHashHarmonic", "SigmaHashSupply", "SigmaHashAmortize", "SigmaHashCrowd", "SigmaHashGain", "SigmaHashCovered", "SigmaHashGreedy", "SigmaHashCertify", "SigmaHashScore", "SigmaHashPolynomial", "SigmaHashPigeon", "SigmaHashForce", "SigmaHashFraction", "SigmaHashInverse", "SigmaHashScaleUp", "SigmaHashRestrict", "SigmaHashOnce", "SigmaHashCRT", "SigmaHashIntervals", "SigmaHashIterate", "SigmaHashExponent", "SigmaHashNormalize", "SigmaHashMain", "SigmaSavingMean", "SigmaSavingColumns", "SigmaSavingLocal", "SigmaSavingCell", "SigmaSavingLayout", "SigmaSavingRegular", "SigmaSavingProfit", "SigmaSavingBlocks", "SigmaSavingDual", "SigmaSavingReplace", "SigmaSavingChronological", "SigmaSavingTransfer", "SigmaSavingInequality", "SigmaSavingBound", "SigmaPickDiagonal", "SigmaPickSpecialize", "SigmaPickAvoid", "SigmaPickAugment", "SigmaPickCopies", "SigmaPickSubset", "SigmaSavingQuotient", "SigmaSavingFlow", "SigmaSavingObstruction", "SigmaSavingLift", "SigmaSavingRows", "SigmaSavingOrder", "SigmaSavingGain", "SigmaSavingTotal", "SigmaSavingPack", "SigmaSavingParameters", "SigmaSavingIndependent", "SigmaSavingEscape", "SigmaSavingSample", "SigmaSavingConcentration", "SigmaSavingRange", "SigmaSavingFour", "SigmaPeelHalf", "SigmaPeelLog", "SigmaSavingRemoval", "SigmaSavingCover", "SigmaSavingRepresentatives", "SigmaSavingUniform", "SigmaSavingBonus", "SigmaSavingDiameter", "SigmaOrderedGreedy", "SigmaOrderedSpans", "SigmaOrderedIndex", "SigmaOrderedBasis", "SigmaOrderedTransitions", "SigmaOrderedPrices", "SigmaOrderedCount", "SigmaOrderedWindow", "SigmaOrderedTrim", "SigmaOrderedRank", "SigmaOrderedReading", "SigmaOrderedValues", "SigmaOrderedDependence", "SigmaOrderedPolynomial", "SigmaOrderedSpecialize", "SigmaOrderedProduct", "SigmaOrderedLocal", "SigmaOrderedBucket", "SigmaOrderedSubpower", "SigmaOrderedFibre", "SigmaOrderedGap", "SigmaOrderedSingle", "SigmaOrderedNoAnchor", "SigmaOrderedTight", "SigmaOrderedLow", "SigmaOrderedStrict", "SigmaOrderedAll", "SigmaOrderedRaise", "SigmaOrderedExponent", "SigmaOrderedThree", "SigmaTwinStep", "SigmaTwinSquare", "SigmaTwinFrobenius", "SigmaTwinReduction", "SigmaTwinAffine", "SigmaTwinLift", "SigmaTwinSeparate", "SigmaTwinBound", "SigmaTwinColumns", "SigmaTwinTwo", "SigmaTwinCoefficients", "SigmaTwinRead", "SigmaTwinUnits", "SigmaTwinGraphs", "SigmaTwinVisits", "SigmaTwinLength", "SigmaAffineSize", "SigmaAffineRoot", "SigmaAffineCubic", "SigmaAffineDigits", "SigmaAffineTable", "SigmaAffinePencil", "SigmaAffineChange", "SigmaAffineChart", "SigmaAffineValues", "SigmaAffineModulus", "SigmaAffineEstimate", "SigmaAffineExact", "SigmaAffineWitness", "SigmaAffineMargin", "SigmaAffineTransport", "SigmaAffineIdentity", "SigmaAffineRational", "SigmaAffineMatching", "SigmaAffinePositive", "SigmaAffineDegrees", "SigmaAffineLinear", "SigmaAffineExclude", "SigmaAffineSamples", "SigmaAffinePath", "SigmaAffineConstant", "SigmaAffineDouble", "SigmaAffineLength", "SigmaAffinePrime", "SigmaAffineCeiling", "SigmaAffineFinite", "SigmaOffsetDefect", "SigmaOffsetJump", "SigmaOffsetNorm", "SigmaOffsetMass", "SigmaOffsetEliminate", "SigmaOffsetHigh", "SigmaOffsetFour", "SigmaOffsetRigidity", "SigmaOffsetWidth", "SigmaOffsetExpansion", "SigmaOffsetBox", "SigmaOffsetShifted", "SigmaOffsetDigits", "SigmaOffsetExact", "SigmaOffsetAdvance", "SigmaOffsetObstruct", "SigmaOffsetLarge", "SigmaPivotsSwitch", "SigmaPivotsMenu", "SigmaPivotsNet", "SigmaPivotsJac", "SigmaPivotsLift", "SigmaPivotsBudget", "SigmaPivotsBound", "SigmaPivotsTotal", "SigmaPivotsContradiction", "SigmaPivotsFunctional", "SigmaPivotsTriple", "SigmaPivotsArithmetic", "SigmaPivotsMatrix", "SigmaPivotsField", "SigmaPivotsAvoid", "SigmaPivotsCopies", "SigmaPivotsPair", "SigmaPivotsPins", "SigmaPivotsSelection", "SigmaPivotsEquation", "SigmaPivotsExponents", "SigmaPivotsIntegral", "SigmaPinnedLine", "SigmaPinnedAlign", "SigmaPinnedConflict", "SigmaPinnedFew", "SigmaPinnedLists", "SigmaPinnedPacket", "SigmaPinnedCurves", "SigmaPinnedUnion", "SigmaPinnedBases", "SigmaPinnedDetermine", "SigmaPinnedRecords", "SigmaPinnedWindows", "SigmaOrbitSpace", "SigmaOrbitPacket", "SigmaOrbitUnits", "SigmaOrbitPlace", "SigmaOrbitSubspace", "SigmaOrbitFirst", "SigmaOrbitLeibniz", "SigmaOrbitOrder", "SigmaOrbitNonsquare", "SigmaOrbitRectangle", "SigmaOrbitTaylor", "SigmaOrbitProduct", "SigmaOrbitSample", "SigmaOrbitInvariance", "SigmaOrbitObstruction", "SigmaOrbitLeading", "SigmaOrbitCoefficient", "SigmaOrbitLowest", "SigmaOrbitDescent", "SigmaOrbitAction", "SigmaOrbitDirection", "SigmaOrbitPositive", "SigmaOrbitNil", "SigmaOrbitCurvature", "SigmaOrbitEvaluate", "SigmaOrbitParity", "SigmaOrbitSimple", "SigmaOrbitLevel", "SigmaOrbitVertex", "SigmaOrbitAxis", "SigmaOrbitAffine", "SigmaOrbitInverse", "SigmaOrbitAlgebra", "SigmaOrbitRow", "SigmaOrbitSpans", "SigmaOrbitExtension", "SigmaOrbitTransition", "SigmaOrbitIntegral", "SigmaOrbitBox", "SigmaOrbitPieces", "SigmaOrbitTests", "SigmaOrbitCriterion", "SigmaTablesBranch", "SigmaTablesRoots", "SigmaTablesClosed", "SigmaTablesConstants", "SigmaTablesDivisors", "SigmaTablesAllowed", "SigmaTablesRing", "SigmaTablesTransport", "SigmaTablesSpan", "SigmaTablesAxes", "SigmaTablesSurface", "SigmaTablesEscape", "SigmaTablesTests", "SigmaTablesCriterion", "SigmaTablesChoice", "SigmaTablesDescend", "SigmaTablesDisjoint", "SigmaTablesMonomials", "SigmaTablesRelation", "SigmaTablesAvoid", "SigmaTablesBroad", "SigmaTablesPrune", "SigmaTablesSparse", "SigmaTablesPacket", "SigmaTablesMargin", "SigmaTablesScale", "SigmaTablesRecord", "SigmaTablesThird", "SigmaTablesPole", "SigmaTablesViolation", "SigmaTablesRoom", "SigmaTablesHeight", "SigmaTablesForced", "SigmaDoubleBezout", "SigmaDoubleJoint", "SigmaDoubleBand", "SigmaDoubleBad", "SigmaDoubleChoose", "SigmaDoubleThreshold", "SigmaDoubleOffers", "SigmaDoubleFiber", "SigmaDoubleFiberAvoid", "SigmaDoubleFiberSparse", "SigmaDoubleFiberPacket", "SigmaDoubleSamples", "SigmaDoubleSelect", "SigmaDoublePick", "SigmaDoubleCharts", "SigmaDoubleFinite", "SigmaDoubleBenefit", "SigmaDoubleShared", "SigmaDoubleCombine", "SigmaDoubleTotal", "SigmaDoubleLift", "SigmaDoubleFamilies", "SigmaDoubleTransfer", "SigmaDoubleBlocks", "SigmaDoubleFrame", "SigmaDoubleBound", "SigmaDoubleExpense", "SigmaDoubleAlgebraic", "SigmaDoubleAxes", "SigmaDoubleMatch", "SigmaDoubleLines", "SigmaDoubleRealize", "SigmaDoubleExclusion", "SigmaDoubleEncode", "SigmaDoubleParameters", "SigmaDoubleLabels", "SigmaDoublePresentation", "SigmaDoubleProjection", "SigmaDoubleAccounts", "SigmaDoubleIndependent", "SigmaDoubleQuotients", "SigmaDoubleRows", "SigmaDoubleAmplify", "SigmaDoubleCutoff", "SigmaDoubleTwo", "SigmaCofactorGeneric", "SigmaCofactorMarks", "SigmaCofactorForward", "SigmaCofactorTriple", "SigmaCofactorDirect", "SigmaCofactorSparse", "SigmaCofactorPool", "SigmaCofactorCover", "SigmaCofactorRare", "SigmaCofactorLists", "SigmaCofactorCompact", "SigmaCofactorHeight", "SigmaCofactorStarts", "SigmaSharpCancellation", "SigmaSharpPrice", "SigmaSharpCharts", "SigmaSharpTransfer", "SigmaSharpLimit", "SigmaSharpSelection", "SigmaSharpDivisors", "SigmaSharpGather", "SigmaSharpCeiling", "SigmaSharpBands", "SigmaSharpJacobian", "SigmaSharpComponents", "SigmaSharpShrink", "SigmaSharpPatch", "SigmaSharpTwice", "SigmaSharpTaylor", "SigmaSharpLines", "SigmaSharpRoofs", "SigmaSharpPole", "SigmaSharpMoving", "SigmaSharpTransverse", "SigmaSharpSmall", "SigmaSharpCancel", "SigmaSharpChange", "SigmaSharpAreas", "SigmaSharpLossless", "SigmaSharpConstant", "SigmaSharpNonzero", "SigmaSharpField", "SigmaSharpDerivatives", "SigmaSharpFormula", "SigmaSharpBounds", "SigmaSharpSurface", "SigmaSharpWalk", "SigmaSharpRational", "SigmaSharpRules", "SigmaSharpOperations", "SigmaSharpPredict", "SigmaSharpLittle", "SigmaSharpEscape", "SigmaSharpMenus", "SigmaSharpFinite", "SigmaPlaceRing", "SigmaPlaceFall", "SigmaPlaceTable", "SigmaPlaceWindow", "SigmaPlaceTangent", "SigmaPlaceUnit", "SigmaPlaceClearing", "SigmaPlaceStable", "SigmaPlaceAvoid", "SigmaPlaceOrders", "SigmaPlaceEven", "SigmaPlaceRoot", "SigmaPlaceRamified", "SigmaPlaceRegion", "SigmaPlaceSetup", "SigmaPlaceDouble", "SigmaPlaceFamily", "SigmaPlaceEntry", "SigmaPlaceCuts", "SigmaPlaceSelect", "SigmaPlaceSavings", "SigmaPlaceSparse", "SigmaPlaceEquations", "SigmaPlaceCoefficients", "SigmaPlaceLift", "SigmaPlaceResidues", "SigmaBranchDiscriminant", "SigmaBranchNonzero", "SigmaBranchModulo", "SigmaBranchSubring", "SigmaBranchThird", "SigmaBranchFlow", "SigmaBranchVanish", "SigmaBranchIdentity", "SigmaBranchObstruction", "SigmaBranchNormal", "SigmaBranchDegrees", "SigmaBranchReduction", "SigmaBranchDetect", "SigmaBranchAffine", "SigmaBranchPoints", "SigmaBranchLayer", "SigmaBranchCollection", "SigmaBranchGenerators", "SigmaBranchMonomials", "SigmaBranchRepresentation", "SigmaBranchEvaluation", "SigmaBranchAvoid", "SigmaBranchCubics", "SigmaRecoverFormula", "SigmaRecoverPositive", "SigmaRecoverReduction", "SigmaRecoverSample", "SigmaRecoverAlgebraic", "SigmaRecoverLift", "SigmaRecoverGraph", "SigmaRecoverState", "SigmaRecoverInvariants", "SigmaRecoverBarrier", "SigmaRecoverCommuting", "SigmaRecoverEuler", "SigmaRecoverSlope", "SigmaRecoverVanish", "SigmaRecoverMotion", "SigmaRecoverOuter", "SigmaRecoverCurves", "SigmaLogarithmWeights", "SigmaLogarithmSlice", "SigmaLogarithmGrouped", "SigmaLogarithmIndependent", "SigmaLogarithmPrimitive", "SigmaLogarithmChain", "SigmaLogarithmPotential", "SigmaLogarithmRatio", "SigmaLogarithmScaling", "SigmaLogarithmStable", "SigmaLogarithmUnit", "SigmaLogarithmAvoid", "SigmaLogarithmCongruences", "SigmaSeparationResultant", "SigmaSeparationDescent", "SigmaSeparationSpecial", "SigmaSeparationFibre", "SigmaSeparationRecovery", "SigmaSeparationPowers", "SigmaSeparationRational", "SigmaSeparationCancellation", "SigmaSeparationInteger", "SigmaSeparationLine", "SigmaSeparationResidues", "SigmaSeparationInvariant", "SigmaAffineLink", "SigmaAffineInverse", "SigmaAffineImages", "SigmaAffineGraph", "SigmaAffineMissing", "SigmaAffineBarrier", "SigmaAffineCoordinates", "SigmaAffineCyclotomic", "SigmaAffineHomogeneous", "SigmaAffineSlopeParts", "SigmaAffineExpansion", "SigmaAffineSlope", "SigmaAffineVelocity", "SigmaAffineIntegral", "SigmaAffineFirst", "SigmaAffineMixed", "SigmaAffineSeparation", "SigmaAffineExclusion", "SigmaAffinePair", "SigmaAffineIndependent", "SigmaAffineFull", "SigmaAffinePlanes", "SigmaAffineGaps", "SigmaFrameDirections", "SigmaFrameDominance", "SigmaFrameIntegral", "SigmaFrameLift", "SigmaFrameBase", "SigmaFrameFree", "SigmaFrameJoint", "SigmaFrameTriple", "SigmaFrameClosure", "SigmaFrameOutputs", "SigmaFrameChain", "SigmaFrameFixed", "SigmaFrameFactor", "SigmaFrameDescent", "SigmaLabelsDetermined", "SigmaLabelsRoots", "SigmaLabelsField", "SigmaLabelsClosed", "SigmaLabelsChoice", "SigmaLabelsDescend", "SigmaLabelsDisjoint", "SigmaLabelsFormula", "SigmaLabelsReadable", "SigmaLabelsRelation", "SigmaLabelsExtend", "SigmaLabelsEquation", "SigmaLabelsPredicted", "SigmaMenusEscape", "SigmaMenusCompact", "SigmaMenusUniform", "SigmaMenusCovered", "SigmaMenusEquations", "SigmaStateRulesIndependence", "SigmaStateRulesEquation", "SigmaStateRulesPredicted", "SigmaStateRulesCovered", "SigmaStateRulesEquations", "SigmaStateRulesMargin", "SigmaStateRulesCost", "SigmaStateRulesLogarithmic", "SigmaCellBudget", "SigmaCellReading", "SigmaCellDirections", "SigmaCellFree", "SigmaCellRelations", "SigmaCellCovers", "SigmaCellGraph", "SigmaCellSecond", "SigmaCellQuotients", "SigmaCellScaled", "SigmaCellLines", "SigmaCellIndependent", "SigmaCertificatesRing", "SigmaCertificatesFractions", "SigmaCertificatesScalars", "SigmaCertificatesField", "SigmaCertificatesClear", "SigmaCertificatesSimple", "SigmaCertificatesIndex", "SigmaCertificatesChart", "SigmaCertificatesRoots", "SigmaCertificatesKey", "SigmaCertificatesPowers", "SigmaCertificatesPrice", "SigmaCertificatesAvoid", "SigmaCertificatesPrime", "SigmaCertificatesSurvive", "SigmaPlaneDetMonomials", "SigmaPlaneDetEvaluation", "SigmaPlaneDetCompare", "SigmaPlaneDetTriangle", "SigmaPlaneDetWeight", "SigmaPlaneDetKernel", "SigmaPlaneDetPacket", "SigmaPlaneDetTogether", "SigmaPlaneDetLabels", "SigmaPlaneDetLift", "SigmaPlaneDetDivisor", "SigmaPlaneDetRoom", "SigmaPlaneDetCost", "SigmaSurfaceDegreeTriangle", "SigmaSurfaceDegreeSavings", "SigmaSurfaceDegreeLayers", "SigmaPrimitivePivot", "SigmaPrimitiveMinimum", "SigmaPrimitivePrincipal", "SigmaTiltForm", "SigmaTiltInverse", "SigmaTiltGrid", "SigmaTiltBound", "SigmaTiltTerm", "SigmaTiltWeights", "SigmaTiltPart", "SigmaTiltPack", "SigmaTiltEquation", "SigmaSurfaceDegreeSlope", "SigmaSurfaceDegreeDirection", "SigmaSurfaceDegreeSurface", "SigmaTiltSupport", "SigmaSurfaceDegreeDescend", "SigmaSurfaceDegreeRelations", "SigmaSurfaceDegreeAssemble", "SigmaSurfaceDegreeRead", "SigmaSurfaceDegreeRealize", "SigmaSurfaceDegreeSmaller", "SigmaSurfaceDegreeMinimal", "SigmaSurfaceDegreeSimple", "SigmaSurfaceDegreeGood", "SigmaSurfaceDegreeIdentify", "SigmaSurfaceDegreeCover", "SigmaSurfaceDegreeEquations", "SigmaSurfaceDegreeLogarithmic", "SigmaProjectionLift", "SigmaProjectionCopies", "SigmaProjectionFrame", "SigmaProjectionRow", "SigmaProjectionIsolate", "SigmaProjectionValues", "SigmaProjectionAxes", "SigmaProjectionAugment", "SigmaProjectionDefect", "SigmaProjectionAdjust", "SigmaProjectionIncidence", "SigmaPencilGridCommon", "SigmaPencilGridTest", "SigmaPencilGridMinor", "SigmaPencilGridUniversal", "SigmaProjectionFree", "SigmaProjectionPlanes", "SigmaProjectionIntercept", "SigmaProjectionSpecialize", "SigmaProjectionDetect", "SigmaProjectionInteger", "SigmaSurfaceRankBoost", "SigmaSurfaceRankIndependent", "SigmaSurfaceRankSeed", "SigmaSurfaceRankSpanning", "SigmaSurfaceRankBound", "SigmaSurfaceRankExchange", "SigmaSurfaceRankAdvance", "SigmaSurfaceRankPropagation", "SigmaSurfaceRankGenerators", "SigmaSurfaceRankSpace", "SigmaSurfaceRankSpecialize", "SigmaSurfaceRankRecord", "SigmaSurfaceRankIdentify", "SigmaSurfaceRankCover", "SigmaSurfaceRankEquations", "SigmaSurfaceRankLogarithmic", "SigmaBothPlacesCofactor", "SigmaBothPlacesUnit", "SigmaBothPlacesTangent", "SigmaBothPlacesAvoid", "SigmaBothPlacesResidue", "SigmaBothPlacesStrip", "SigmaBothPlacesLeading", "SigmaBothPlacesRational", "SigmaBothPlacesQuadratic", "SigmaBothPlacesProducts", "SigmaBothPlacesRow", "SigmaBothPlacesCuts", "SigmaBothPlacesEquations", "SigmaBothPlacesCongruences", "SigmaReverseExtend", "SigmaReverseRich", "SigmaReverseDouble", "SigmaReverseInitial", "SigmaReverseCap", "SigmaReverseFields", "SigmaReverseCount", "SigmaReverseTower", "SigmaReversePrograms", "SigmaReverseSingle", "SigmaReverseSimultaneous", "SigmaReverseCover", "SigmaReverseEquations", "SigmaReverseLogarithmic", "SigmaFlatCoverKernel", "SigmaFlatCoverTrim", "SigmaFlatCoverWitness", "SigmaFlatCoverExtend", "SigmaFlatCoverBound", "SigmaFlatCoverCount", "SigmaFlatCoverMore", "SigmaFlatCoverCover", "SigmaFlatCoverExponent", "SigmaFlatCoverEvaluation", "SigmaFlatCoverRecords", "SigmaFlatCoverStates", "SigmaFlatCoverRules", "SigmaFlatCoverSurfaces", "SigmaFlatCoverSubspaces", "SigmaFlatCoverPrograms", "SigmaTranslatedPrimeStep", "SigmaTranslatedPrimeContribution", "SigmaTranslatedPrimeTaylor", "SigmaTranslatedPrimeLeading", "SigmaTranslatedPrimeGain", "SigmaTranslatedPrimeTerms", "SigmaTranslatedPrimeCycle", "SigmaTranslatedPrimeChange", "SigmaTranslatedPrimeCeiling", "SigmaTranslatedPrimeObstruction", "SigmaRecurrenceRoots", "SigmaRecurrencePool", "SigmaRecurrencePeriod", "SigmaRecurrenceDivisibility", "SigmaRecurrencePowers", "SigmaRecurrenceAnnihilator", "SigmaRecurrenceMask", "SigmaRecurrenceRelation", "SigmaRecurrencePigeonhole", "SigmaRecurrenceBox", "SigmaRecurrenceInterpolation", "SigmaRecurrenceExpansion", "SigmaRecurrenceProgression", "SigmaRecurrenceCompanion", "SigmaRecurrenceQuasiPolynomial", "SigmaRecurrenceIdentities", "SigmaRecurrenceTable", "SigmaRecurrenceTransition", "SigmaRecurrenceStrict", "SigmaRecurrenceReject", "SigmaRecurrenceWidth", "SigmaRecurrenceLogarithmic", "SigmaRecurrencePure", "SigmaCorrespondenceGraph", "SigmaCorrespondenceGenerated", "SigmaCorrespondenceEvaluation", "SigmaCorrespondenceImplicit", "SigmaCorrespondenceMotion", "SigmaCorrespondenceScale", "SigmaCorrespondenceStep", "SigmaCorrespondenceDiscrepancy", "SigmaCorrespondenceResidual", "SigmaCorrespondencePath", "SigmaCorrespondenceContinue", "SigmaCorrespondenceHull", "SigmaCorrespondenceStable", "SigmaCorrespondenceSeed", "SigmaCorrespondenceMinimum", "SigmaCorrespondenceTypes", "SigmaCorrespondenceDependence", "SigmaCorrespondenceShift", "SigmaCorrespondenceRelation", "SigmaCorrespondenceFirst", "SigmaCorrespondenceDeterminism", "SigmaCorrespondenceZeroSets", "SigmaCorrespondenceQuotients", "SigmaCorrespondenceBridge", "SigmaCorrespondenceFinite", "SigmaCorrespondenceConvert", "SigmaCorrespondenceTriads", "SigmaCorrespondenceTripleKernels", "SigmaCorrespondenceCoding", "SigmaWidePathLift", "SigmaWidePathSelect", "SigmaWidePathEvaluate", "SigmaWidePathPredict", "SigmaWidePathTrack", "SigmaWidePathSurfaces", "SigmaWidePathRules", "SigmaWidePathFrame", "SigmaWidePathMotion", "SigmaWidePathExchange", "SigmaWidePathPath", "SigmaWidePathRank", "SigmaTrackCoefficients", "SigmaTrackSegments", "SigmaTrackCenter", "SigmaTrackFailure", "SigmaTrackRecurrence", "SigmaTrackTrim", "SigmaTrackLogarithmic", "SigmaTrackAvoid", "SigmaTrackEncode", "SigmaTrackObstruction", "SigmaTrackHitting", "SigmaTrackGrowthNarrow", "SigmaTrackGrowthHit", "SigmaTrackGrowthDisjoint", "SigmaTrackGrowthSum", "SigmaTrackGrowthBlock", "SigmaTrackGrowthScale", "SigmaTrackGrowthDescent", "SigmaTrackGrowthLower", "SigmaTrackGrowthSaving", "SigmaTrackGrowthOrbit", "SigmaTableFactorSquare", "SigmaTableFactorClear", "SigmaTableFactorConstant", "SigmaTableFactorSigned", "SigmaTableFactorDivisor", "SigmaTableFactorRigidity", "SigmaLocalizationValuation", "SigmaLocalizationDrop", "SigmaLocalizationDecrease", "SigmaLocalizationField", "SigmaLocalizationNormalize", "SigmaLocalizationDescend", "SigmaLocalizationIntegral", "SigmaBandDependent", "SigmaBandPrice", "SigmaBandCurve", "SigmaBandUnit", "SigmaBandRegular", "SigmaBandImplicit", "SigmaBandOutgoing", "SigmaBandIncoming", "SigmaBandSegment", "SigmaBandAreas", "SigmaBandScale", "SigmaBandPrecision", "SigmaBandHeight", "SigmaExtendedTransport", "SigmaExtendedFlux", "SigmaExtendedRoute", "SigmaExtendedSafe", "SigmaExtendedIdentify", "SigmaExtendedReady", "SigmaExtendedRatio", "SigmaExtendedExtend", "SigmaExtendedStable", "SigmaExtendedTypes", "SigmaExtendedSeed", "SigmaExtendedMinimum", "SigmaExtendedPrepared", "SigmaExtendedShift", "SigmaExtendedRecurrence", "SigmaEncodingEmbed", "SigmaEncodingBridge", "SigmaEncodingRoots", "SigmaEncodingImages", "SigmaEncodingLevels", "SigmaEncodingView", "SigmaEncodingFollow", "SigmaEncodingTypes", "SigmaConvertChange", "SigmaConvertEvaluate", "SigmaWideCoefficients", "SigmaWideEvaluate", "SigmaWideScope", "SigmaWideVanish", "SigmaWideTrack", "SigmaWideSurfaces", "SigmaWideExchange", "SigmaWideMargins", "SigmaWideRun", "SigmaWideLog", "SigmaWideChange", "SigmaWideBounds", "SigmaWideAvailable", "SigmaWideSegment", "SigmaWideRank", "SigmaWideFractions", "SigmaWideRoute", "SigmaWideSpan", "SigmaWideStructured", "SigmaSeriesCenter", "SigmaSeriesContinue", "SigmaSeriesCover", "SigmaSeriesLength", "SigmaSeriesHitting", "SigmaProductGrowthDescent", "SigmaProductGrowthHit", "SigmaProductGrowthOrbit", "SigmaProductGrowthGain", "SigmaProductGrowthEventual", "SigmaTriPrice", "SigmaTriSelect", "SigmaTriBlock", "SigmaTriJacobian", "SigmaTriScalar", "SigmaTriNormalize", "SigmaTriCost", "SigmaTriLog", "SigmaTriTransfer", "SigmaTriNonzero", "SigmaTriInside", "SigmaTriBudget", "SigmaTriOverflow", "SigmaTriShared", "SigmaTriContradiction", "SigmaTriPrefix", "SigmaTriLayout", "SigmaTriReindex", "SigmaTriReplace", "SigmaTriHistory", "SigmaTriAmplify", "SigmaTriPattern", "SigmaTriCopy", "SigmaTriFilter", "SigmaTriSamples", "SigmaTriFinite", "SigmaTriOrdered", "SigmaTriGreedy", "SigmaTriInitial", "SigmaTriPackets", "SigmaTriIndependent", "SigmaTriAccounts", "SigmaTriExist", "SigmaTriCommon", "SigmaTriBounded", "SigmaTriNoSix", "SigmaTriSelected", "SigmaTriSaturation", "SigmaTriPropagation", "SigmaTallOrders", "SigmaTallPrice", "SigmaTallVolume", "SigmaTallSelect", "SigmaTallDeterminant", "SigmaTallBalance", "SigmaTallTransfer", "SigmaTallBudget", "SigmaTallLayout", "SigmaTallPattern", "SigmaTallSamples", "SigmaTallGreedy", "SigmaTallPackets", "SigmaTallAccounts", "SigmaTallIndependent", "SigmaTallIndependence", "SigmaTallPropagation"]


def application_path(name):
    return ("three-minima/" if name == "SigmaThreeMinAll" else "ratios/" if name == "SigmaRatioAll" else "words/" if name == "SigmaExtensionAll" else "") + name + ".lean"


def run(cmd, cwd=BASE, env=None):
    p = sp.run([str(x) for x in cmd], cwd=cwd, env=env,
               stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    if p.returncode:
        raise RuntimeError(f"{cmd} (exit {p.returncode})\n{p.stdout}")
    return p.stdout


def require(b, message):
    if not b:
        raise RuntimeError(message)


def check(f, expected):
    require(hashlib.sha256(f.read_bytes()).hexdigest() == expected,
            f"hash mismatch for {f}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oai-root', type=Path, required=True, help='lean directory in the OpenAI Math checkout, containing OAI/')
    ap.add_argument('--lean', type=Path, help='Path to an actual Lean binary, not a shim')
    ap.add_argument('--mathlib', type=Path, help='path to the Mathlib checkout, required for compilation')
    ap.add_argument('--packages', type=Path,
                    help='defaults to the directory containing mathlib in the project or the packages directory of a standalone mathlib')
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--sources-only', action='store_true')
    ap.add_argument('--target', help='check this application module and its dependencies')
    a = ap.parse_args()
    require(a.jobs > 0, 'jobs must be positive')
    v = '4.34.1'
    meta = json.loads((BASE/'sources.json').read_text())
    check(BASE/'graph.json', meta['graph'])

    graph = json.loads((BASE/'graph.json').read_text())
    require(len(graph) == 916, 'incomplete closure')
    paths = {n: n.replace('.', '/') + '.lean' for n in graph}
    require(set(paths.values()) == set(meta['modules']), 'wrong file list')
    for f, hashes in meta['modules'].items():
        check(a.oai_root/f, hashes['4.34.1'])
    applications = json.loads((BASE/'applications.json').read_text())
    require({application_path(n) for n in APPLICATIONS} == set(applications), 'wrong application list')
    for f, digest in applications.items():
        check(BASE/f, digest)
    selected = APPLICATIONS
    if a.target:
        known = set(APPLICATIONS)
        needed = set()
        todo = [a.target]
        while todo:
            n = todo.pop()
            if n in needed:
                continue
            require(n in known, f'unknown application {n}')
            needed.add(n)
            source = (BASE/application_path(n)).read_text()
            todo.extend(re.findall(r'^(?:public |meta )?import +(Sigma[a-zA-Z0-9._]+)', source, re.M))
        selected = [n for n in APPLICATIONS if n in needed]
        print(f'Target {a.target} uses {len(selected)} application modules', flush=True)
    with tempfile.TemporaryDirectory(prefix='sigma-vojta-') as name:
        root = Path(name).resolve()
        src = root/'src'
        obj = root/'obj'
        obj.mkdir()
        for f, hashes in meta['modules'].items():
            (src/f).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(a.oai_root/f, src/f)
            check(src/f, hashes[v])
        print(f"Source hashes checked for {len(paths)} modules, Lean {v}", flush=True)
        if a.sources_only:
            return
        require(a.lean and a.mathlib, 'specify --lean and --mathlib for compilation')
        lean = a.lean.resolve()
        version = run([lean, '--version']).strip()
        require(meta['lean'][v] in version, f'unexpected toolchain {version}')
        math = a.mathlib.resolve()
        require(run(['git', 'rev-parse', 'HEAD'], math).strip() == meta['mathlib'][v],
                'wrong Mathlib revision')
        pkg = a.packages or (math.parent if math.parent.name == 'packages' else math/'.lake/packages')
        mlib = math/'.lake/build/lib/lean'
        require((mlib/'Mathlib.olean').exists(), 'build Mathlib or get its cache first')
        libs = [obj, mlib] + [p/'.lake/build/lib/lean' for p in pkg.resolve().iterdir()
                              if p.is_dir() and p.name != 'mathlib']
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)),
                   LEAN_SYSROOT=str(lean.parent.parent), LEAN_NUM_THREADS="3",
                   PATH=str(lean.parent) + os.pathsep + os.environ['PATH'])
        print(version, meta['mathlib'][v], flush=True)
        args = [lean, '-j2', '-DautoImplicit=false', '-DwarningAsError=true']
        deps = {n: {d for d in targets if d in graph} for n, targets in graph.items()}
        users = {n: set() for n in graph}
        for n, targets in deps.items():
            for d in targets:
                users[d].add(n)

        @functools.lru_cache(None)
        def rank(n):
            return 1 + max((rank(u) for u in users[n]), default=0)

        def build(n):
            f = Path(paths[n])
            out = obj/f.with_suffix('.olean')
            out.parent.mkdir(parents=True, exist_ok=True)
            msg = run(args + ['-o', out, f], src, env)
            if msg.strip():
                print(n, msg, flush=True)

        pending, done, active = set(graph), set(), {}
        with cf.ThreadPoolExecutor(max_workers=a.jobs) as pool:
            while pending or active:
                for n in sorted((n for n in pending if deps[n] <= done),
                                key=lambda n: (-rank(n), -len(users[n]), n)):
                    if len(active) == a.jobs:
                        break
                    pending.remove(n)
                    active[pool.submit(build, n)] = n
                require(active, 'cyclic dependency')
                batch, _ = cf.wait(active, return_when=cf.FIRST_COMPLETED)
                for f in batch:
                    f.result()
                    done.add(active.pop(f))
                    if len(done) % 50 == 0 or len(done) == len(graph):
                        print(f"Built {len(done)}/{len(graph)}", flush=True)

        def replay(name, expected):
            lines = run([lean.parent/'leanchecker', '--verbose', name], src, env).splitlines()
            actual = {l[len('replaying '):] for l in lines if l.startswith('replaying ')}
            require(actual == expected, f"replay mismatch for {name}: {actual ^ expected}")
            print(f"Kernel replay OK: {name}, {len(actual)} module(s)", flush=True)

        for n in selected:
            f = n + '.lean'
            shutil.copyfile(BASE/application_path(n), src/f)
            output = run(args + ['-DrelaxedAutoImplicit=false', '-o', obj/(n+'.olean'), f], src, env)
            print(hashlib.sha256((src/f).read_bytes()).hexdigest(), f, output, sep='\n', flush=True)
            expected = ((BASE/'three-minima'/'axioms.txt') if n == 'SigmaThreeMinAll' else
                        (BASE/'ratios'/'axioms.txt') if n == 'SigmaRatioAll' else
                        (BASE/'words'/'axioms.txt') if n == 'SigmaExtensionAll' else
                        (BASE/'checks'/(n+'.axioms.txt'))).read_text()
            require('depends on axioms:' in output and output.strip() == expected.strip() and
                    all(l.endswith((' does not depend on any axioms',' depends on axioms: [propext, Classical.choice, Quot.sound]', ' depends on axioms: [propext, Quot.sound]', ' depends on axioms: [propext]', ' depends on axioms: [Quot.sound]'))
                        for l in output.splitlines() if l.strip()), f"axiom check for {n}")
        replay('OAI', set(graph))
        for n in selected:
            replay(n, {n})


if __name__ == '__main__':
    main()
