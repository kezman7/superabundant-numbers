module
public import SuperabundantBounds.RecordFramework
@[expose] public section
namespace SuperabundantBounds
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem record_block_0 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 328498717450075650878400 2 3=true := by
  decide +kernel

theorem record_block_1 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 164249358725037825439200 4 7=true := by
  decide +kernel

theorem record_block_2 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 82124679362518912719600 8 15=true := by
  decide +kernel

theorem record_block_3 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 13687446560419818786600 48 124=true := by
  decide +kernel

theorem record_block_4 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 4562482186806606262200 144 403=true := by
  decide +kernel

theorem record_block_5 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 1520827395602202087400 432 1240=true := by
  decide +kernel

theorem record_block_6 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 101388493040146805826 6480 22506=true := by
  decide +kernel

theorem record_block_7 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 20277698608029361165 32400 116281=true := by
  decide +kernel

theorem record_block_8 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 4055539721605872233 162000 585156=true := by
  decide +kernel

theorem record_block_9 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 811107944321174446 810000 2929531=true := by
  decide +kernel

theorem record_block_10 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 506942465200734029133 1296 3751=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_6
  · exact record_block_7
  · exact record_block_8
  · exact record_block_9

theorem record_block_11 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 41062339681259456359800 16 31=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_3
  · exact record_block_4
  · exact record_block_5
  · exact record_block_10

theorem record_block_12 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 6843723280209909393300 96 252=true := by
  decide +kernel

theorem record_block_13 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 2281241093403303131100 288 819=true := by
  decide +kernel

theorem record_block_14 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 760413697801101043700 864 2520=true := by
  decide +kernel

theorem record_block_15 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 50694246520073402913 12960 45738=true := by
  decide +kernel

theorem record_block_16 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 10138849304014680582 64800 236313=true := by
  decide +kernel

theorem record_block_17 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 2027769860802936116 324000 1189188=true := by
  decide +kernel

theorem record_block_18 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 405553972160587223 1620000 5953563=true := by
  decide +kernel

theorem record_block_19 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 253471232600367014566 2592 7623=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_15
  · exact record_block_16
  · exact record_block_17
  · exact record_block_18

theorem record_block_20 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 16898082173357800971 38880 137592=true := by
  decide +kernel

theorem record_block_21 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 3379616434671560194 194400 710892=true := by
  decide +kernel

theorem record_block_22 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 675923286934312038 972000 3577392=true := by
  decide +kernel

theorem record_block_23 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 135184657386862407 4860000 17909892=true := by
  decide +kernel

theorem record_block_24 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 27036931477372481 24300000 89572392=true := by
  decide +kernel

theorem record_block_25 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 84490410866789004855 7776 22932=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_20
  · exact record_block_21
  · exact record_block_22
  · exact record_block_23
  · exact record_block_24

theorem record_block_26 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 20531169840629728179900 32 63=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_12
  · exact record_block_13
  · exact record_block_14
  · exact record_block_19
  · exact record_block_25

theorem record_block_27 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 3421861640104954696650 192 508=true := by
  decide +kernel

theorem record_block_28 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 1140620546701651565550 576 1651=true := by
  decide +kernel

theorem record_block_29 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 380206848900550521850 1728 5080=true := by
  decide +kernel

theorem record_block_30 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 25347123260036701456 25920 92202=true := by
  decide +kernel

theorem record_block_31 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 5069424652007340291 129600 476377=true := by
  decide +kernel

theorem record_block_32 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 1013884930401468058 648000 2397252=true := by
  decide +kernel

theorem record_block_33 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 202776986080293611 3240000 12001627=true := by
  decide +kernel

theorem record_block_34 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 126735616300183507283 5184 15367=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_30
  · exact record_block_31
  · exact record_block_32
  · exact record_block_33

theorem record_block_35 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 8449041086678900485 77760 277368=true := by
  decide +kernel

theorem record_block_36 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 1689808217335780097 388800 1433068=true := by
  decide +kernel

theorem record_block_37 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 337961643467156019 1944000 7211568=true := by
  decide +kernel

theorem record_block_38 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 67592328693431203 9720000 36104068=true := by
  decide +kernel

theorem record_block_39 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 13518465738686240 48600000 180566568=true := by
  decide +kernel

theorem record_block_40 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 42245205433394502427 15552 46228=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_35
  · exact record_block_36
  · exact record_block_37
  · exact record_block_38
  · exact record_block_39

theorem record_block_41 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 2816347028892966828 233280 832866=true := by
  decide +kernel

theorem record_block_42 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 563269405778593365 1166400 4303141=true := by
  decide +kernel

theorem record_block_43 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 112653881155718673 5832000 21654516=true := by
  decide +kernel

theorem record_block_44 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 22530776231143734 29160000 108411391=true := by
  decide +kernel

theorem record_block_45 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 4506155246228746 145800000 542195766=true := by
  decide +kernel

theorem record_block_46 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 901231049245749 729000000 2711117641=true := by
  decide +kernel

theorem record_block_47 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 14081735144464834142 46656 138811=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_41
  · exact record_block_42
  · exact record_block_43
  · exact record_block_44
  · exact record_block_45
  · exact record_block_46

theorem record_block_48 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 10265584920314864089950 64 127=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_27
  · exact record_block_28
  · exact record_block_29
  · exact record_block_34
  · exact record_block_40
  · exact record_block_47

theorem record_block_49 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 1710930820052477348325 384 1020=true := by
  decide +kernel
#check record_block_49

theorem record_block_50 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 570310273350825782775 1152 3315=true := by
  decide +kernel

theorem record_block_51 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 190103424450275260925 3456 10200=true := by
  decide +kernel

theorem record_block_52 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 63367808150091753641 10368 30855=true := by
  decide +kernel

theorem record_block_53 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 4224520543339450242 155520 556920=true := by
  decide +kernel

theorem record_block_54 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 844904108667890048 777600 2877420=true := by
  decide +kernel

theorem record_block_55 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 168980821733578009 3888000 14479920=true := by
  decide +kernel

theorem record_block_56 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 33796164346715601 19440000 72492420=true := by
  decide +kernel

theorem record_block_57 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 6759232869343120 97200000 362554920=true := by
  decide +kernel

theorem record_block_58 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 21122602716697251213 31104 92820=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_53
  · exact record_block_54
  · exact record_block_55
  · exact record_block_56
  · exact record_block_57

theorem record_block_59 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 1408173514446483414 466560 1672290=true := by
  decide +kernel

theorem record_block_60 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 281634702889296682 2332800 8640165=true := by
  decide +kernel

theorem record_block_61 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 56326940577859336 11664000 43479540=true := by
  decide +kernel

theorem record_block_62 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 11265388115571867 58320000 217676415=true := by
  decide +kernel

theorem record_block_63 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 2253077623114373 291600000 1088660790=true := by
  decide +kernel

theorem record_block_64 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 450615524622874 1458000000 5443582665=true := by
  decide +kernel

theorem record_block_65 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 7040867572232417071 93312 278715=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_59
  · exact record_block_60
  · exact record_block_61
  · exact record_block_62
  · exact record_block_63
  · exact record_block_64

theorem record_block_66 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 469391171482161138 1399680 5018400=true := by
  decide +kernel

theorem record_block_67 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 93878234296432227 6998400 25928400=true := by
  decide +kernel

theorem record_block_68 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 18775646859286445 34992000 130478400=true := by
  decide +kernel

theorem record_block_69 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 3755129371857289 174960000 653228400=true := by
  decide +kernel

theorem record_block_70 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 751025874371457 874800000 3266978400=true := by
  decide +kernel

theorem record_block_71 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 150205174874291 4374000000 16335728400=true := by
  decide +kernel

theorem record_block_72 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 30041034974858 21870000000 81679478400=true := by
  decide +kernel

theorem record_block_73 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 2346955857410805690 279936 836400=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_66
  · exact record_block_67
  · exact record_block_68
  · exact record_block_69
  · exact record_block_70
  · exact record_block_71
  · exact record_block_72

theorem record_block_74 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 5132792460157432044975 128 255=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_49
  · exact record_block_50
  · exact record_block_51
  · exact record_block_52
  · exact record_block_58
  · exact record_block_65
  · exact record_block_73

theorem record_block_75 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 855465410026238674162 768 2044=true := by
  decide +kernel

theorem record_block_76 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 285155136675412891387 2304 6643=true := by
  decide +kernel

theorem record_block_77 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 95051712225137630462 6912 20440=true := by
  decide +kernel

theorem record_block_78 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 31683904075045876820 20736 61831=true := by
  decide +kernel

theorem record_block_79 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 2112260271669725121 311040 1116024=true := by
  decide +kernel

theorem record_block_80 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 422452054333945024 1555200 5766124=true := by
  decide +kernel

theorem record_block_81 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 84490410866789004 7776000 29016624=true := by
  decide +kernel

theorem record_block_82 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 16898082173357800 38880000 145269124=true := by
  decide +kernel

theorem record_block_83 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 3379616434671560 194400000 726531624=true := by
  decide +kernel

theorem record_block_84 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 10561301358348625606 62208 186004=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_79
  · exact record_block_80
  · exact record_block_81
  · exact record_block_82
  · exact record_block_83

theorem record_block_85 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 704086757223241707 933120 3351138=true := by
  decide +kernel

theorem record_block_86 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 140817351444648341 4665600 17314213=true := by
  decide +kernel

theorem record_block_87 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 28163470288929668 23328000 87129588=true := by
  decide +kernel

theorem record_block_88 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 5632694057785933 116640000 436206463=true := by
  decide +kernel

theorem record_block_89 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 1126538811557186 583200000 2181590838=true := by
  decide +kernel

theorem record_block_90 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 225307762311437 2916000000 10908512713=true := by
  decide +kernel

theorem record_block_91 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 3520433786116208535 186624 558523=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_85
  · exact record_block_86
  · exact record_block_87
  · exact record_block_88
  · exact record_block_89
  · exact record_block_90

theorem record_block_92 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 234695585741080569 2799360 10056480=true := by
  decide +kernel

theorem record_block_93 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 46939117148216113 13996800 51958480=true := by
  decide +kernel

theorem record_block_94 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 9387823429643222 69984000 261468480=true := by
  decide +kernel

theorem record_block_95 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 1877564685928644 349920000 1309018480=true := by
  decide +kernel

theorem record_block_96 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 375512937185728 1749600000 6546768480=true := by
  decide +kernel

theorem record_block_97 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 75102587437145 8748000000 32735518480=true := by
  decide +kernel

theorem record_block_98 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 15020517487429 43740000000 163679268480=true := by
  decide +kernel

theorem record_block_99 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 1173477928705402845 559872 1676080=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_92
  · exact record_block_93
  · exact record_block_94
  · exact record_block_95
  · exact record_block_96
  · exact record_block_97
  · exact record_block_98
#check record_block_99

theorem record_block_100 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 78231861913693523 8398080 30172506=true := by
  decide +kernel

theorem record_block_101 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 15646372382738704 41990400 155891281=true := by
  decide +kernel

theorem record_block_102 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 3129274476547740 209952000 784485156=true := by
  decide +kernel

theorem record_block_103 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 625854895309548 1049760000 3927454531=true := by
  decide +kernel

theorem record_block_104 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 125170979061909 5248800000 19642301406=true := by
  decide +kernel

theorem record_block_105 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 25034195812381 26244000000 98216535781=true := by
  decide +kernel

theorem record_block_106 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 5006839162476 131220000000 491087707656=true := by
  decide +kernel

theorem record_block_107 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 1001367832495 656100000000 2455443567031=true := by
  decide +kernel

theorem record_block_108 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 391159309568467615 1679616 5028751=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_100
  · exact record_block_101
  · exact record_block_102
  · exact record_block_103
  · exact record_block_104
  · exact record_block_105
  · exact record_block_106
  · exact record_block_107

theorem record_block_109 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 2566396230078716022487 256 511=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_75
  · exact record_block_76
  · exact record_block_77
  · exact record_block_78
  · exact record_block_84
  · exact record_block_91
  · exact record_block_99
  · exact record_block_108

theorem record_block_110 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 427732705013119337081 1536 4092=true := by
  decide +kernel

theorem record_block_111 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 142577568337706445693 4608 13299=true := by
  decide +kernel

theorem record_block_112 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 47525856112568815231 13824 40920=true := by
  decide +kernel

theorem record_block_113 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 15841952037522938410 41472 123783=true := by
  decide +kernel

theorem record_block_114 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 1056130135834862560 622080 2234232=true := by
  decide +kernel

theorem record_block_115 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 211226027166972512 3110400 11543532=true := by
  decide +kernel

theorem record_block_116 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 42245205433394502 15552000 58090032=true := by
  decide +kernel

theorem record_block_117 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 8449041086678900 77760000 290822532=true := by
  decide +kernel

theorem record_block_118 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 1689808217335780 388800000 1454485032=true := by
  decide +kernel

theorem record_block_119 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 5280650679174312803 124416 372372=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_114
  · exact record_block_115
  · exact record_block_116
  · exact record_block_117
  · exact record_block_118

theorem record_block_120 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 352043378611620853 1866240 6708834=true := by
  decide +kernel

theorem record_block_121 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 70408675722324170 9331200 34662309=true := by
  decide +kernel

theorem record_block_122 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 14081735144464834 46656000 174429684=true := by
  decide +kernel

theorem record_block_123 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 2816347028892966 233280000 873266559=true := by
  decide +kernel

theorem record_block_124 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 563269405778593 1166400000 4367450934=true := by
  decide +kernel

theorem record_block_125 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 112653881155718 5832000000 21838372809=true := by
  decide +kernel

theorem record_block_126 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 1760216893058104267 373248 1118139=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_120
  · exact record_block_121
  · exact record_block_122
  · exact record_block_123
  · exact record_block_124
  · exact record_block_125

theorem record_block_127 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 117347792870540284 5598720 20132640=true := by
  decide +kernel

theorem record_block_128 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 23469558574108056 27993600 104018640=true := by
  decide +kernel

theorem record_block_129 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 4693911714821611 139968000 523448640=true := by
  decide +kernel

theorem record_block_130 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 938782342964322 699840000 2620598640=true := by
  decide +kernel

theorem record_block_131 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 187756468592864 3499200000 13106348640=true := by
  decide +kernel

theorem record_block_132 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 37551293718572 17496000000 65535098640=true := by
  decide +kernel

theorem record_block_133 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 7510258743714 87480000000 327678848640=true := by
  decide +kernel

theorem record_block_134 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 586738964352701422 1119744 3355440=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_127
  · exact record_block_128
  · exact record_block_129
  · exact record_block_130
  · exact record_block_131
  · exact record_block_132
  · exact record_block_133

theorem record_block_135 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 39115930956846761 16796160 60404058=true := by
  decide +kernel

theorem record_block_136 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 7823186191369352 83980800 312087633=true := by
  decide +kernel

theorem record_block_137 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 1564637238273870 419904000 1570505508=true := by
  decide +kernel

theorem record_block_138 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 312927447654774 2099520000 7862594883=true := by
  decide +kernel

theorem record_block_139 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 62585489530954 10497600000 39323041758=true := by
  decide +kernel

theorem record_block_140 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 12517097906190 52488000000 196625276133=true := by
  decide +kernel

theorem record_block_141 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 2503419581238 262440000000 983136448008=true := by
  decide +kernel

theorem record_block_142 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 500683916247 1312200000000 4915692307383=true := by
  decide +kernel

theorem record_block_143 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 195579654784233807 3359232 10067343=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_135
  · exact record_block_136
  · exact record_block_137
  · exact record_block_138
  · exact record_block_139
  · exact record_block_140
  · exact record_block_141
  · exact record_block_142

theorem record_block_144 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 13038643652282253 50388480 181218312=true := by
  decide +kernel

theorem record_block_145 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 2607728730456450 251942400 936294612=true := by
  decide +kernel

theorem record_block_146 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 521545746091290 1259712000 4711676112=true := by
  decide +kernel

theorem record_block_147 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 104309149218258 6298560000 23588583612=true := by
  decide +kernel

theorem record_block_148 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 20861829843651 31492800000 117973121112=true := by
  decide +kernel

theorem record_block_149 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 4172365968730 157464000000 589895808612=true := by
  decide +kernel
#check record_block_149

theorem record_block_150 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 834473193746 787320000000 2949509246112=true := by
  decide +kernel

theorem record_block_151 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 166894638749 3936600000000 14747576433612=true := by
  decide +kernel

theorem record_block_152 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 33378927749 19683000000000 73737912371112=true := by
  decide +kernel

theorem record_block_153 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 65193218261411269 10077696 30203052=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_144
  · exact record_block_145
  · exact record_block_146
  · exact record_block_147
  · exact record_block_148
  · exact record_block_149
  · exact record_block_150
  · exact record_block_151
  · exact record_block_152

theorem record_block_154 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 1283198115039358011243 512 1023=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_110
  · exact record_block_111
  · exact record_block_112
  · exact record_block_113
  · exact record_block_119
  · exact record_block_126
  · exact record_block_134
  · exact record_block_143
  · exact record_block_153

theorem record_block_155 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 213866352506559668540 3072 8188=true := by
  decide +kernel

theorem record_block_156 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 71288784168853222846 9216 26611=true := by
  decide +kernel

theorem record_block_157 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 23762928056284407615 27648 81880=true := by
  decide +kernel

theorem record_block_158 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 7920976018761469205 82944 247687=true := by
  decide +kernel

theorem record_block_159 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 528065067917431280 1244160 4470648=true := by
  decide +kernel

theorem record_block_160 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 105613013583486256 6220800 23098348=true := by
  decide +kernel

theorem record_block_161 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 21122602716697251 31104000 116236848=true := by
  decide +kernel

theorem record_block_162 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 4224520543339450 155520000 581929348=true := by
  decide +kernel

theorem record_block_163 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 844904108667890 777600000 2910391848=true := by
  decide +kernel

theorem record_block_164 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 2640325339587156401 248832 745108=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_159
  · exact record_block_160
  · exact record_block_161
  · exact record_block_162
  · exact record_block_163

theorem record_block_165 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 176021689305810426 3732480 13424226=true := by
  decide +kernel

theorem record_block_166 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 35204337861162085 18662400 69358501=true := by
  decide +kernel

theorem record_block_167 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 7040867572232417 93312000 349029876=true := by
  decide +kernel

theorem record_block_168 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 1408173514446483 466560000 1747386751=true := by
  decide +kernel

theorem record_block_169 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 281634702889296 2332800000 8739171126=true := by
  decide +kernel

theorem record_block_170 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 56326940577859 11664000000 43698093001=true := by
  decide +kernel

theorem record_block_171 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 880108446529052133 746496 2237371=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_165
  · exact record_block_166
  · exact record_block_167
  · exact record_block_168
  · exact record_block_169
  · exact record_block_170

theorem record_block_172 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 58673896435270142 11197440 40284960=true := by
  decide +kernel

theorem record_block_173 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 11734779287054028 55987200 208138960=true := by
  decide +kernel

theorem record_block_174 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 2346955857410805 279936000 1047408960=true := by
  decide +kernel

theorem record_block_175 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 469391171482161 1399680000 5243758960=true := by
  decide +kernel

theorem record_block_176 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 93878234296432 6998400000 26225508960=true := by
  decide +kernel

theorem record_block_177 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 18775646859286 34992000000 131134258960=true := by
  decide +kernel

theorem record_block_178 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 3755129371857 174960000000 655678008960=true := by
  decide +kernel

theorem record_block_179 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 293369482176350711 2239488 6714160=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_172
  · exact record_block_173
  · exact record_block_174
  · exact record_block_175
  · exact record_block_176
  · exact record_block_177
  · exact record_block_178

theorem record_block_180 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 19557965478423380 33592320 120867162=true := by
  decide +kernel

theorem record_block_181 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 3911593095684676 167961600 624480337=true := by
  decide +kernel

theorem record_block_182 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 782318619136935 839808000 3142546212=true := by
  decide +kernel

theorem record_block_183 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 156463723827387 4199040000 15732875587=true := by
  decide +kernel

theorem record_block_184 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 31292744765477 20995200000 78684522462=true := by
  decide +kernel

theorem record_block_185 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 6258548953095 104976000000 393442756837=true := by
  decide +kernel

theorem record_block_186 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 1251709790619 524880000000 1967233928712=true := by
  decide +kernel

theorem record_block_187 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 250341958123 2624400000000 9836189788087=true := by
  decide +kernel

theorem record_block_188 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 97789827392116903 6718464 20144527=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_180
  · exact record_block_181
  · exact record_block_182
  · exact record_block_183
  · exact record_block_184
  · exact record_block_185
  · exact record_block_186
  · exact record_block_187

theorem record_block_189 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 6519321826141126 100776960 362613768=true := by
  decide +kernel

theorem record_block_190 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 1303864365228225 503884800 1873504468=true := by
  decide +kernel

theorem record_block_191 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 260772873045645 2519424000 9427957968=true := by
  decide +kernel

theorem record_block_192 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 52154574609129 12597120000 47200225468=true := by
  decide +kernel

theorem record_block_193 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 10430914921825 62985600000 236061562968=true := by
  decide +kernel

theorem record_block_194 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 2086182984365 314928000000 1180368250468=true := by
  decide +kernel

theorem record_block_195 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 417236596873 1574640000000 5901901687968=true := by
  decide +kernel

theorem record_block_196 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 83447319374 7873200000000 29509568875468=true := by
  decide +kernel

theorem record_block_197 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 16689463874 39366000000000 147547904812968=true := by
  decide +kernel

theorem record_block_198 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 32596609130705634 20155392 60435628=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_189
  · exact record_block_190
  · exact record_block_191
  · exact record_block_192
  · exact record_block_193
  · exact record_block_194
  · exact record_block_195
  · exact record_block_196
  · exact record_block_197

theorem record_block_199 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 2173107275380375 302330880 1087853586=true := by
  decide +kernel
#check record_block_199

theorem record_block_200 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 434621455076075 1511654400 5620576861=true := by
  decide +kernel

theorem record_block_201 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 86924291015215 7558272000 28284193236=true := by
  decide +kernel

theorem record_block_202 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 17384858203043 37791360000 141602275111=true := by
  decide +kernel

theorem record_block_203 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 3476971640608 188956800000 708192684486=true := by
  decide +kernel

theorem record_block_204 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 695394328121 944784000000 3541144731361=true := by
  decide +kernel

theorem record_block_205 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 139078865624 4723920000000 17705904965736=true := by
  decide +kernel

theorem record_block_206 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 27815773124 23619600000000 88529706137611=true := by
  decide +kernel

theorem record_block_207 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 5563154624 118098000000000 442648711996986=true := by
  decide +kernel

theorem record_block_208 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 1112630924 590490000000000 2213243741293861=true := by
  decide +kernel

theorem record_block_209 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 10865536376901878 60466176 181308931=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_199
  · exact record_block_200
  · exact record_block_201
  · exact record_block_202
  · exact record_block_203
  · exact record_block_204
  · exact record_block_205
  · exact record_block_206
  · exact record_block_207
  · exact record_block_208

theorem record_block_210 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 641599057519679005621 1024 2047=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_155
  · exact record_block_156
  · exact record_block_157
  · exact record_block_158
  · exact record_block_164
  · exact record_block_171
  · exact record_block_179
  · exact record_block_188
  · exact record_block_198
  · exact record_block_209

theorem record_block_211 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 106933176253279834270 6144 16380=true := by
  decide +kernel

theorem record_block_212 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 35644392084426611423 18432 53235=true := by
  decide +kernel

theorem record_block_213 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 11881464028142203807 55296 163800=true := by
  decide +kernel

theorem record_block_214 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 3960488009380734602 165888 495495=true := by
  decide +kernel

theorem record_block_215 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 264032533958715640 2488320 8943480=true := by
  decide +kernel

theorem record_block_216 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 52806506791743128 12441600 46207980=true := by
  decide +kernel

theorem record_block_217 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 10561301358348625 62208000 232530480=true := by
  decide +kernel

theorem record_block_218 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 2112260271669725 311040000 1164142980=true := by
  decide +kernel

theorem record_block_219 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 422452054333945 1555200000 5822205480=true := by
  decide +kernel

theorem record_block_220 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 1320162669793578200 497664 1490580=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_215
  · exact record_block_216
  · exact record_block_217
  · exact record_block_218
  · exact record_block_219

theorem record_block_221 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 88010844652905213 7464960 26855010=true := by
  decide +kernel

theorem record_block_222 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 17602168930581042 37324800 138750885=true := by
  decide +kernel

theorem record_block_223 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 3520433786116208 186624000 698230260=true := by
  decide +kernel

theorem record_block_224 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 704086757223241 933120000 3495627135=true := by
  decide +kernel

theorem record_block_225 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 140817351444648 4665600000 17482611510=true := by
  decide +kernel

theorem record_block_226 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 28163470288929 23328000000 87417533385=true := by
  decide +kernel

theorem record_block_227 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 440054223264526066 1492992 4475835=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_221
  · exact record_block_222
  · exact record_block_223
  · exact record_block_224
  · exact record_block_225
  · exact record_block_226

theorem record_block_228 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 29336948217635071 22394880 80589600=true := by
  decide +kernel

theorem record_block_229 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 5867389643527014 111974400 416379600=true := by
  decide +kernel

theorem record_block_230 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 1173477928705402 559872000 2095329600=true := by
  decide +kernel

theorem record_block_231 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 234695585741080 2799360000 10490079600=true := by
  decide +kernel

theorem record_block_232 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 46939117148216 13996800000 52463829600=true := by
  decide +kernel

theorem record_block_233 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 9387823429643 69984000000 262332579600=true := by
  decide +kernel

theorem record_block_234 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 1877564685928 349920000000 1311676329600=true := by
  decide +kernel

theorem record_block_235 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 146684741088175355 4478976 13431600=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_228
  · exact record_block_229
  · exact record_block_230
  · exact record_block_231
  · exact record_block_232
  · exact record_block_233
  · exact record_block_234

theorem record_block_236 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 9778982739211690 67184640 241793370=true := by
  decide +kernel

theorem record_block_237 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 1955796547842338 335923200 1249265745=true := by
  decide +kernel

theorem record_block_238 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 391159309568467 1679616000 6286627620=true := by
  decide +kernel

theorem record_block_239 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 78231861913693 8398080000 31473436995=true := by
  decide +kernel

theorem record_block_240 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 15646372382738 41990400000 157407483870=true := by
  decide +kernel

theorem record_block_241 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 3129274476547 209952000000 787077718245=true := by
  decide +kernel

theorem record_block_242 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 625854895309 1049760000000 3935428890120=true := by
  decide +kernel

theorem record_block_243 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 125170979061 5248800000000 19677184749495=true := by
  decide +kernel

theorem record_block_244 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 48894913696058451 13436928 40298895=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_236
  · exact record_block_237
  · exact record_block_238
  · exact record_block_239
  · exact record_block_240
  · exact record_block_241
  · exact record_block_242
  · exact record_block_243

theorem record_block_245 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 3259660913070563 201553920 725404680=true := by
  decide +kernel

theorem record_block_246 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 651932182614112 1007769600 3747924180=true := by
  decide +kernel

theorem record_block_247 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 130386436522822 5038848000 18860521680=true := by
  decide +kernel

theorem record_block_248 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 26077287304564 25194240000 94423509180=true := by
  decide +kernel

theorem record_block_249 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 5215457460912 125971200000 472238446680=true := by
  decide +kernel
#check record_block_249

theorem record_block_250 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 1043091492182 629856000000 2361313134180=true := by
  decide +kernel

theorem record_block_251 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 208618298436 3149280000000 11806686571680=true := by
  decide +kernel

theorem record_block_252 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 41723659687 15746400000000 59033553759180=true := by
  decide +kernel

theorem record_block_253 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 8344731937 78732000000000 295167889696680=true := by
  decide +kernel

theorem record_block_254 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 16298304565352817 40310784 120900780=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_245
  · exact record_block_246
  · exact record_block_247
  · exact record_block_248
  · exact record_block_249
  · exact record_block_250
  · exact record_block_251
  · exact record_block_252
  · exact record_block_253

theorem record_block_255 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 1086553637690187 604661760 2176238610=true := by
  decide +kernel

theorem record_block_256 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 217310727538037 3023308800 11243899485=true := by
  decide +kernel

theorem record_block_257 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 43462145507607 15116544000 56582203860=true := by
  decide +kernel

theorem record_block_258 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 8692429101521 75582720000 283273725735=true := by
  decide +kernel

theorem record_block_259 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 1738485820304 377913600000 1416731335110=true := by
  decide +kernel

theorem record_block_260 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 347697164060 1889568000000 7084019381985=true := by
  decide +kernel

theorem record_block_261 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 69539432812 9447840000000 35420459616360=true := by
  decide +kernel

theorem record_block_262 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 13907886562 47239200000000 177102660788235=true := by
  decide +kernel

theorem record_block_263 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 2781577312 236196000000000 885513666647610=true := by
  decide +kernel

theorem record_block_264 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 556315462 1180980000000000 4427568695944485=true := by
  decide +kernel

theorem record_block_265 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 5432768188450939 120932352 362706435=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_255
  · exact record_block_256
  · exact record_block_257
  · exact record_block_258
  · exact record_block_259
  · exact record_block_260
  · exact record_block_261
  · exact record_block_262
  · exact record_block_263
  · exact record_block_264

theorem record_block_266 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 362184545896729 1813985280 6528740400=true := by
  decide +kernel

theorem record_block_267 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 72436909179345 9069926400 33731825400=true := by
  decide +kernel

theorem record_block_268 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 14487381835869 45349632000 169747250400=true := by
  decide +kernel

theorem record_block_269 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 2897476367173 226748160000 849824375400=true := by
  decide +kernel

theorem record_block_270 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 579495273434 1133740800000 4250210000400=true := by
  decide +kernel

theorem record_block_271 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 115899054686 5668704000000 21252138125400=true := by
  decide +kernel

theorem record_block_272 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 23179810937 28343520000000 106261778750400=true := by
  decide +kernel

theorem record_block_273 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 4635962187 141717600000000 531309981875400=true := by
  decide +kernel

theorem record_block_274 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 927192437 708588000000000 2656550997500400=true := by
  decide +kernel

theorem record_block_275 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 185438487 3542940000000000 13282756075625400=true := by
  decide +kernel

theorem record_block_276 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 37087697 17714700000000000 66413781466250400=true := by
  decide +kernel

theorem record_block_277 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 1810922729483646 362797056 1088123400=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_266
  · exact record_block_267
  · exact record_block_268
  · exact record_block_269
  · exact record_block_270
  · exact record_block_271
  · exact record_block_272
  · exact record_block_273
  · exact record_block_274
  · exact record_block_275
  · exact record_block_276

theorem record_block_278 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 320799528759839502810 2048 4095=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_211
  · exact record_block_212
  · exact record_block_213
  · exact record_block_214
  · exact record_block_220
  · exact record_block_227
  · exact record_block_235
  · exact record_block_244
  · exact record_block_254
  · exact record_block_265
  · exact record_block_277

theorem record_block_279 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 53466588126639917135 12288 32764=true := by
  decide +kernel

theorem record_block_280 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 17822196042213305711 36864 106483=true := by
  decide +kernel

theorem record_block_281 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 5940732014071101903 110592 327640=true := by
  decide +kernel

theorem record_block_282 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 1980244004690367301 331776 991111=true := by
  decide +kernel

theorem record_block_283 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 132016266979357820 4976640 17889144=true := by
  decide +kernel

theorem record_block_284 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 26403253395871564 24883200 92427244=true := by
  decide +kernel

theorem record_block_285 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 5280650679174312 124416000 465117744=true := by
  decide +kernel

theorem record_block_286 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 1056130135834862 622080000 2328570244=true := by
  decide +kernel

theorem record_block_287 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 211226027166972 3110400000 11645832744=true := by
  decide +kernel

theorem record_block_288 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 660081334896789100 995328 2981524=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_283
  · exact record_block_284
  · exact record_block_285
  · exact record_block_286
  · exact record_block_287

theorem record_block_289 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 44005422326452606 14929920 53716578=true := by
  decide +kernel

theorem record_block_290 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 8801084465290521 74649600 277535653=true := by
  decide +kernel

theorem record_block_291 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 1760216893058104 373248000 1396631028=true := by
  decide +kernel

theorem record_block_292 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 352043378611620 1866240000 6992107903=true := by
  decide +kernel

theorem record_block_293 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 70408675722324 9331200000 34969492278=true := by
  decide +kernel

theorem record_block_294 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 14081735144464 46656000000 174856414153=true := by
  decide +kernel

theorem record_block_295 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 220027111632263033 2985984 8952763=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_289
  · exact record_block_290
  · exact record_block_291
  · exact record_block_292
  · exact record_block_293
  · exact record_block_294

theorem record_block_296 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 14668474108817535 44789760 161198880=true := by
  decide +kernel

theorem record_block_297 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 2933694821763507 223948800 832860880=true := by
  decide +kernel

theorem record_block_298 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 586738964352701 1119744000 4191170880=true := by
  decide +kernel

theorem record_block_299 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 117347792870540 5598720000 20982720880=true := by
  decide +kernel
#check record_block_299

theorem record_block_300 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 23469558574108 27993600000 104940470880=true := by
  decide +kernel

theorem record_block_301 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 4693911714821 139968000000 524729220880=true := by
  decide +kernel

theorem record_block_302 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 938782342964 699840000000 2623672970880=true := by
  decide +kernel

theorem record_block_303 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 73342370544087677 8957952 26866480=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_296
  · exact record_block_297
  · exact record_block_298
  · exact record_block_299
  · exact record_block_300
  · exact record_block_301
  · exact record_block_302

theorem record_block_304 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 4889491369605845 134369280 483645786=true := by
  decide +kernel

theorem record_block_305 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 977898273921169 671846400 2498836561=true := by
  decide +kernel

theorem record_block_306 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 195579654784233 3359232000 12574790436=true := by
  decide +kernel

theorem record_block_307 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 39115930956846 16796160000 62954559811=true := by
  decide +kernel

theorem record_block_308 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 7823186191369 83980800000 314853406686=true := by
  decide +kernel

theorem record_block_309 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 1564637238273 419904000000 1574347641061=true := by
  decide +kernel

theorem record_block_310 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 312927447654 2099520000000 7871818812936=true := by
  decide +kernel

theorem record_block_311 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 62585489530 10497600000000 39359174672311=true := by
  decide +kernel

theorem record_block_312 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 24447456848029225 26873856 80607631=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_304
  · exact record_block_305
  · exact record_block_306
  · exact record_block_307
  · exact record_block_308
  · exact record_block_309
  · exact record_block_310
  · exact record_block_311

theorem record_block_313 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 1629830456535281 403107840 1450986504=true := by
  decide +kernel

theorem record_block_314 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 325966091307056 2015539200 7496763604=true := by
  decide +kernel

theorem record_block_315 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 65193218261411 10077696000 37725649104=true := by
  decide +kernel

theorem record_block_316 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 13038643652282 50388480000 188870076604=true := by
  decide +kernel

theorem record_block_317 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 2607728730456 251942400000 944592214104=true := by
  decide +kernel

theorem record_block_318 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 521545746091 1259712000000 4723202901604=true := by
  decide +kernel

theorem record_block_319 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 104309149218 6298560000000 23616256339104=true := by
  decide +kernel

theorem record_block_320 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 20861829843 31492800000000 118081523526604=true := by
  decide +kernel

theorem record_block_321 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 4172365968 157464000000000 590407859464104=true := by
  decide +kernel

theorem record_block_322 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 8149152282676408 80621568 241831084=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_313
  · exact record_block_314
  · exact record_block_315
  · exact record_block_316
  · exact record_block_317
  · exact record_block_318
  · exact record_block_319
  · exact record_block_320
  · exact record_block_321

theorem record_block_323 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 543276818845093 1209323520 4353008658=true := by
  decide +kernel

theorem record_block_324 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 108655363769018 6046617600 22490544733=true := by
  decide +kernel

theorem record_block_325 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 21731072753803 30233088000 113178225108=true := by
  decide +kernel

theorem record_block_326 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 4346214550760 151165440000 566616626983=true := by
  decide +kernel

theorem record_block_327 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 869242910152 755827200000 2833808636358=true := by
  decide +kernel

theorem record_block_328 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 173848582030 3779136000000 14169768683233=true := by
  decide +kernel

theorem record_block_329 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 34769716406 18895680000000 70849568917608=true := by
  decide +kernel

theorem record_block_330 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 6953943281 94478400000000 354248570089483=true := by
  decide +kernel

theorem record_block_331 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 1390788656 472392000000000 1771243575948858=true := by
  decide +kernel

theorem record_block_332 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 278157731 2361960000000000 8856218605245733=true := by
  decide +kernel

theorem record_block_333 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 2716384094225469 241864704 725501443=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_323
  · exact record_block_324
  · exact record_block_325
  · exact record_block_326
  · exact record_block_327
  · exact record_block_328
  · exact record_block_329
  · exact record_block_330
  · exact record_block_331
  · exact record_block_332

theorem record_block_334 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 181092272948364 3627970560 13059075120=true := by
  decide +kernel

theorem record_block_335 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 36218454589672 18139852800 67471888120=true := by
  decide +kernel

theorem record_block_336 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 7243690917934 90699264000 339535953120=true := by
  decide +kernel

theorem record_block_337 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 1448738183586 453496320000 1699856278120=true := by
  decide +kernel

theorem record_block_338 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 289747636717 2267481600000 8501457903120=true := by
  decide +kernel

theorem record_block_339 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 57949527343 11337408000000 42509466028120=true := by
  decide +kernel

theorem record_block_340 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 11589905468 56687040000000 212549506653120=true := by
  decide +kernel

theorem record_block_341 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 2317981093 283435200000000 1062749709778120=true := by
  decide +kernel

theorem record_block_342 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 463596218 1417176000000000 5313750725403120=true := by
  decide +kernel

theorem record_block_343 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 92719243 7085880000000000 26568755803528120=true := by
  decide +kernel

theorem record_block_344 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 18543848 35429400000000000 132843781194153120=true := by
  decide +kernel

theorem record_block_345 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 905461364741823 725594112 2176512520=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_334
  · exact record_block_335
  · exact record_block_336
  · exact record_block_337
  · exact record_block_338
  · exact record_block_339
  · exact record_block_340
  · exact record_block_341
  · exact record_block_342
  · exact record_block_343
  · exact record_block_344

theorem record_block_346 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 60364090982788 10883911680 39177274506=true := by
  decide +kernel

theorem record_block_347 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 12072818196557 54419558400 202415918281=true := by
  decide +kernel

theorem record_block_348 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 2414563639311 272097792000 1018609137156=true := by
  decide +kernel

theorem record_block_349 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 482912727862 1360488960000 5099575231531=true := by
  decide +kernel
#check record_block_349

theorem record_block_350 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 96582545572 6802444800000 25504405703406=true := by
  decide +kernel

theorem record_block_351 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 19316509114 34012224000000 127528558062781=true := by
  decide +kernel

theorem record_block_352 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 3863301822 170061120000000 637649319859656=true := by
  decide +kernel

theorem record_block_353 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 772660364 850305600000000 3188253128844031=true := by
  decide +kernel

theorem record_block_354 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 154532072 4251528000000000 15941272173765906=true := by
  decide +kernel

theorem record_block_355 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 30906414 21257640000000000 79706367398375281=true := by
  decide +kernel

theorem record_block_356 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 6181282 106288200000000000 398531843521422156=true := by
  decide +kernel

theorem record_block_357 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 1236256 531441000000000000 1992659224136656531=true := by
  decide +kernel

theorem record_block_358 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 301820454913941 2176782336 6529545751=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_346
  · exact record_block_347
  · exact record_block_348
  · exact record_block_349
  · exact record_block_350
  · exact record_block_351
  · exact record_block_352
  · exact record_block_353
  · exact record_block_354
  · exact record_block_355
  · exact record_block_356
  · exact record_block_357

theorem record_block_359 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 160399764379919751405 4096 8191=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_279
  · exact record_block_280
  · exact record_block_281
  · exact record_block_282
  · exact record_block_288
  · exact record_block_295
  · exact record_block_303
  · exact record_block_312
  · exact record_block_322
  · exact record_block_333
  · exact record_block_345
  · exact record_block_358

theorem record_block_360 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 26733294063319958567 24576 65532=true := by
  decide +kernel

theorem record_block_361 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 8911098021106652855 73728 212979=true := by
  decide +kernel

theorem record_block_362 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 2970366007035550951 221184 655320=true := by
  decide +kernel

theorem record_block_363 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 990122002345183650 663552 1982343=true := by
  decide +kernel

theorem record_block_364 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 66008133489678910 9953280 35780472=true := by
  decide +kernel

theorem record_block_365 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 13201626697935782 49766400 184865772=true := by
  decide +kernel

theorem record_block_366 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 2640325339587156 248832000 930292272=true := by
  decide +kernel

theorem record_block_367 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 528065067917431 1244160000 4657424772=true := by
  decide +kernel

theorem record_block_368 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 105613013583486 6220800000 23293087272=true := by
  decide +kernel

theorem record_block_369 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 330040667448394550 1990656 5963412=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_364
  · exact record_block_365
  · exact record_block_366
  · exact record_block_367
  · exact record_block_368

theorem record_block_370 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 22002711163226303 29859840 107439714=true := by
  decide +kernel

theorem record_block_371 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 4400542232645260 149299200 555105189=true := by
  decide +kernel

theorem record_block_372 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 880108446529052 746496000 2793432564=true := by
  decide +kernel

theorem record_block_373 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 176021689305810 3732480000 13985069439=true := by
  decide +kernel

theorem record_block_374 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 35204337861162 18662400000 69943253814=true := by
  decide +kernel

theorem record_block_375 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 7040867572232 93312000000 349734175689=true := by
  decide +kernel

theorem record_block_376 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 110013555816131516 5971968 17906619=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_370
  · exact record_block_371
  · exact record_block_372
  · exact record_block_373
  · exact record_block_374
  · exact record_block_375

theorem record_block_377 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 7334237054408767 89579520 322417440=true := by
  decide +kernel

theorem record_block_378 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 1466847410881753 447897600 1665823440=true := by
  decide +kernel

theorem record_block_379 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 293369482176350 2239488000 8382853440=true := by
  decide +kernel

theorem record_block_380 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 58673896435270 11197440000 41968003440=true := by
  decide +kernel

theorem record_block_381 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 11734779287054 55987200000 209893753440=true := by
  decide +kernel

theorem record_block_382 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 2346955857410 279936000000 1049522503440=true := by
  decide +kernel

theorem record_block_383 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 469391171482 1399680000000 5247666253440=true := by
  decide +kernel

theorem record_block_384 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 36671185272043838 17915904 53736240=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_377
  · exact record_block_378
  · exact record_block_379
  · exact record_block_380
  · exact record_block_381
  · exact record_block_382
  · exact record_block_383

theorem record_block_385 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 2444745684802922 268738560 967350618=true := by
  decide +kernel

theorem record_block_386 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 488949136960584 1343692800 4997978193=true := by
  decide +kernel

theorem record_block_387 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 97789827392116 6718464000 25151116068=true := by
  decide +kernel

theorem record_block_388 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 19557965478423 33592320000 125916805443=true := by
  decide +kernel

theorem record_block_389 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 3911593095684 167961600000 629745252318=true := by
  decide +kernel

theorem record_block_390 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 782318619136 839808000000 3148887486693=true := by
  decide +kernel

theorem record_block_391 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 156463723827 4199040000000 15744598658568=true := by
  decide +kernel

theorem record_block_392 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 31292744765 20995200000000 78723154517943=true := by
  decide +kernel

theorem record_block_393 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 12223728424014612 53747712 161225103=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_385
  · exact record_block_386
  · exact record_block_387
  · exact record_block_388
  · exact record_block_389
  · exact record_block_390
  · exact record_block_391
  · exact record_block_392

theorem record_block_394 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 814915228267640 806215680 2902150152=true := by
  decide +kernel

theorem record_block_395 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 162983045653528 4031078400 14994442452=true := by
  decide +kernel

theorem record_block_396 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 32596609130705 20155392000 75455903952=true := by
  decide +kernel

theorem record_block_397 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 6519321826141 100776960000 377763211452=true := by
  decide +kernel

theorem record_block_398 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 1303864365228 503884800000 1889299748952=true := by
  decide +kernel

theorem record_block_399 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 260772873045 2519424000000 9446982436452=true := by
  decide +kernel
#check record_block_399

theorem record_block_400 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 52154574609 12597120000000 47235395873952=true := by
  decide +kernel

theorem record_block_401 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 10430914921 62985600000000 236177463061452=true := by
  decide +kernel

theorem record_block_402 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 2086182984 314928000000000 1180887798998952=true := by
  decide +kernel

theorem record_block_403 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 4074576141338204 161243136 483691692=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_394
  · exact record_block_395
  · exact record_block_396
  · exact record_block_397
  · exact record_block_398
  · exact record_block_399
  · exact record_block_400
  · exact record_block_401
  · exact record_block_402

theorem record_block_404 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 271638409422546 2418647040 8706548754=true := by
  decide +kernel

theorem record_block_405 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 54327681884509 12093235200 44983835229=true := by
  decide +kernel

theorem record_block_406 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 10865536376901 60466176000 226370267604=true := by
  decide +kernel

theorem record_block_407 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 2173107275380 302330880000 1133302429479=true := by
  decide +kernel

theorem record_block_408 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 434621455076 1511654400000 5667963238854=true := by
  decide +kernel

theorem record_block_409 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 86924291015 7558272000000 28341267285729=true := by
  decide +kernel

theorem record_block_410 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 17384858203 37791360000000 141707787520104=true := by
  decide +kernel

theorem record_block_411 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 3476971640 188956800000000 708540388691979=true := by
  decide +kernel

theorem record_block_412 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 695394328 944784000000000 3542703394551354=true := by
  decide +kernel

theorem record_block_413 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 139078865 4723920000000000 17713518423848229=true := by
  decide +kernel

theorem record_block_414 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 1358192047112734 483729408 1451091459=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_404
  · exact record_block_405
  · exact record_block_406
  · exact record_block_407
  · exact record_block_408
  · exact record_block_409
  · exact record_block_410
  · exact record_block_411
  · exact record_block_412
  · exact record_block_413

theorem record_block_415 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 90546136474182 7255941120 26119744560=true := by
  decide +kernel

theorem record_block_416 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 18109227294836 36279705600 134952013560=true := by
  decide +kernel

theorem record_block_417 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 3621845458967 181398528000 679113358560=true := by
  decide +kernel

theorem record_block_418 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 724369091793 906992640000 3399920083560=true := by
  decide +kernel

theorem record_block_419 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 144873818358 4534963200000 17003953708560=true := by
  decide +kernel

theorem record_block_420 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 28974763671 22674816000000 85024121833560=true := by
  decide +kernel

theorem record_block_421 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 5794952734 113374080000000 425124962458560=true := by
  decide +kernel

theorem record_block_422 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 1158990546 566870400000000 2125629165583560=true := by
  decide +kernel

theorem record_block_423 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 231798109 2834352000000000 10628150181208560=true := by
  decide +kernel

theorem record_block_424 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 46359621 14171760000000000 53140755259333560=true := by
  decide +kernel

theorem record_block_425 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 9271924 70858800000000000 265703780649958560=true := by
  decide +kernel

theorem record_block_426 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 452730682370911 1451188224 4353290760=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_415
  · exact record_block_416
  · exact record_block_417
  · exact record_block_418
  · exact record_block_419
  · exact record_block_420
  · exact record_block_421
  · exact record_block_422
  · exact record_block_423
  · exact record_block_424
  · exact record_block_425

theorem record_block_427 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 30182045491394 21767823360 78359331978=true := by
  decide +kernel

theorem record_block_428 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 6036409098278 108839116800 404856548553=true := by
  decide +kernel

theorem record_block_429 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 1207281819655 544195584000 2037342631428=true := by
  decide +kernel

theorem record_block_430 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 241456363931 2720977920000 10199773045803=true := by
  decide +kernel

theorem record_block_431 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 48291272786 13604889600000 51011925117678=true := by
  decide +kernel

theorem record_block_432 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 9658254557 68024448000000 255072685477053=true := by
  decide +kernel

theorem record_block_433 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 1931650911 340122240000000 1275376487273928=true := by
  decide +kernel

theorem record_block_434 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 386330182 1700611200000000 6376895496258303=true := by
  decide +kernel

theorem record_block_435 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 77266036 8503056000000000 31884490541180178=true := by
  decide +kernel

theorem record_block_436 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 15453207 42515280000000000 159422465765789553=true := by
  decide +kernel

theorem record_block_437 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 3090641 212576400000000000 797112341888836428=true := by
  decide +kernel

theorem record_block_438 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 618128 1062882000000000000 3985561722504070803=true := by
  decide +kernel

theorem record_block_439 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 150910227456970 4353564672 13059888663=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_427
  · exact record_block_428
  · exact record_block_429
  · exact record_block_430
  · exact record_block_431
  · exact record_block_432
  · exact record_block_433
  · exact record_block_434
  · exact record_block_435
  · exact record_block_436
  · exact record_block_437
  · exact record_block_438

theorem record_block_440 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 10060681830464 65303470080 235078094232=true := by
  decide +kernel

theorem record_block_441 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 2012136366092 326517350400 1214570153532=true := by
  decide +kernel

theorem record_block_442 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 402427273218 1632586752000 6112030450032=true := by
  decide +kernel

theorem record_block_443 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 80485454643 8162933760000 30599331932532=true := by
  decide +kernel

theorem record_block_444 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 16097090928 40814668800000 153035839345032=true := by
  decide +kernel

theorem record_block_445 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 3219418185 204073344000000 765218376407532=true := by
  decide +kernel

theorem record_block_446 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 643883637 1020366720000000 3826131061720032=true := by
  decide +kernel

theorem record_block_447 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 128776727 5101833600000000 19130694488282532=true := by
  decide +kernel

theorem record_block_448 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 25755345 25509168000000000 95653511621095032=true := by
  decide +kernel

theorem record_block_449 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 5151069 127545840000000000 478267597285157532=true := by
  decide +kernel
#check record_block_449

theorem record_block_450 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 1030213 637729200000000000 2391338025605470032=true := by
  decide +kernel

theorem record_block_451 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 206042 3188646000000000000 11956690167207032532=true := by
  decide +kernel

theorem record_block_452 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 41208 15943230000000000000 59783450875214845032=true := by
  decide +kernel

theorem record_block_453 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 50303409152323 13060694016 39179682372=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_440
  · exact record_block_441
  · exact record_block_442
  · exact record_block_443
  · exact record_block_444
  · exact record_block_445
  · exact record_block_446
  · exact record_block_447
  · exact record_block_448
  · exact record_block_449
  · exact record_block_450
  · exact record_block_451
  · exact record_block_452

theorem record_block_454 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 80199882189959875702 8192 16383=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_360
  · exact record_block_361
  · exact record_block_362
  · exact record_block_363
  · exact record_block_369
  · exact record_block_376
  · exact record_block_384
  · exact record_block_393
  · exact record_block_403
  · exact record_block_414
  · exact record_block_426
  · exact record_block_439
  · exact record_block_453

theorem record_block_455 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 13366647031659979283 49152 131068=true := by
  decide +kernel

theorem record_block_456 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 4455549010553326427 147456 425971=true := by
  decide +kernel

theorem record_block_457 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 1485183003517775475 442368 1310680=true := by
  decide +kernel

theorem record_block_458 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 495061001172591825 1327104 3964807=true := by
  decide +kernel

theorem record_block_459 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 33004066744839455 19906560 71563128=true := by
  decide +kernel

theorem record_block_460 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 6600813348967891 99532800 369742828=true := by
  decide +kernel

theorem record_block_461 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 1320162669793578 497664000 1860641328=true := by
  decide +kernel

theorem record_block_462 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 264032533958715 2488320000 9315133828=true := by
  decide +kernel

theorem record_block_463 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 52806506791743 12441600000 46587596328=true := by
  decide +kernel

theorem record_block_464 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 165020333724197275 3981312 11927188=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_459
  · exact record_block_460
  · exact record_block_461
  · exact record_block_462
  · exact record_block_463

theorem record_block_465 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 11001355581613151 59719680 214885986=true := by
  decide +kernel

theorem record_block_466 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 2200271116322630 298598400 1110244261=true := by
  decide +kernel

theorem record_block_467 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 440054223264526 1492992000 5587035636=true := by
  decide +kernel

theorem record_block_468 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 88010844652905 7464960000 27970992511=true := by
  decide +kernel

theorem record_block_469 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 17602168930581 37324800000 139890776886=true := by
  decide +kernel

theorem record_block_470 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 3520433786116 186624000000 699489698761=true := by
  decide +kernel

theorem record_block_471 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 55006777908065758 11943936 35814331=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_465
  · exact record_block_466
  · exact record_block_467
  · exact record_block_468
  · exact record_block_469
  · exact record_block_470

theorem record_block_472 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 3667118527204383 179159040 644854560=true := by
  decide +kernel

theorem record_block_473 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 733423705440876 895795200 3331748560=true := by
  decide +kernel

theorem record_block_474 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 146684741088175 4478976000 16766218560=true := by
  decide +kernel

theorem record_block_475 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 29336948217635 22394880000 83938568560=true := by
  decide +kernel

theorem record_block_476 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 5867389643527 111974400000 419800318560=true := by
  decide +kernel

theorem record_block_477 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 1173477928705 559872000000 2099109068560=true := by
  decide +kernel

theorem record_block_478 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 234695585741 2799360000000 10495652818560=true := by
  decide +kernel

theorem record_block_479 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 18335592636021919 35831808 107475760=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_472
  · exact record_block_473
  · exact record_block_474
  · exact record_block_475
  · exact record_block_476
  · exact record_block_477
  · exact record_block_478

theorem record_block_480 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 1222372842401461 537477120 1934760282=true := by
  decide +kernel

theorem record_block_481 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 244474568480292 2687385600 9996261457=true := by
  decide +kernel

theorem record_block_482 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 48894913696058 13436928000 50303767332=true := by
  decide +kernel

theorem record_block_483 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 9778982739211 67184640000 251841296707=true := by
  decide +kernel

theorem record_block_484 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 1955796547842 335923200000 1259528943582=true := by
  decide +kernel

theorem record_block_485 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 391159309568 1679616000000 6297967177957=true := by
  decide +kernel

theorem record_block_486 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 78231861913 8398080000000 31490158349832=true := by
  decide +kernel

theorem record_block_487 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 15646372382 41990400000000 157451114209207=true := by
  decide +kernel

theorem record_block_488 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 6111864212007306 107495424 322460047=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_480
  · exact record_block_481
  · exact record_block_482
  · exact record_block_483
  · exact record_block_484
  · exact record_block_485
  · exact record_block_486
  · exact record_block_487

theorem record_block_489 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 407457614133820 1612431360 5804477448=true := by
  decide +kernel

theorem record_block_490 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 81491522826764 8062156800 29989800148=true := by
  decide +kernel

theorem record_block_491 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 16298304565352 40310784000 150916413648=true := by
  decide +kernel

theorem record_block_492 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 3259660913070 201553920000 755549481148=true := by
  decide +kernel

theorem record_block_493 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 651932182614 1007769600000 3778714818648=true := by
  decide +kernel

theorem record_block_494 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 130386436522 5038848000000 18894541506148=true := by
  decide +kernel

theorem record_block_495 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 26077287304 25194240000000 94473674943648=true := by
  decide +kernel

theorem record_block_496 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 5215457460 125971200000000 472369342131148=true := by
  decide +kernel

theorem record_block_497 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 1043091492 629856000000000 2361847678068648=true := by
  decide +kernel

theorem record_block_498 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 2037288070669102 322486272 967412908=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_489
  · exact record_block_490
  · exact record_block_491
  · exact record_block_492
  · exact record_block_493
  · exact record_block_494
  · exact record_block_495
  · exact record_block_496
  · exact record_block_497

theorem record_block_499 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 135819204711273 4837294080 17413628946=true := by
  decide +kernel
#check record_block_499

theorem record_block_500 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 27163840942254 24186470400 89970416221=true := by
  decide +kernel

theorem record_block_501 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 5432768188450 120932352000 452754352596=true := by
  decide +kernel

theorem record_block_502 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 1086553637690 604661760000 2266674034471=true := by
  decide +kernel

theorem record_block_503 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 217310727538 3023308800000 11336272443846=true := by
  decide +kernel

theorem record_block_504 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 43462145507 15116544000000 56684264490721=true := by
  decide +kernel

theorem record_block_505 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 8692429101 75582720000000 283424224725096=true := by
  decide +kernel

theorem record_block_506 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 1738485820 377913600000000 1417124025896971=true := by
  decide +kernel

theorem record_block_507 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 347697164 1889568000000000 7085623031756346=true := by
  decide +kernel

theorem record_block_508 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 69539432 9447840000000000 35428118061053221=true := by
  decide +kernel

theorem record_block_509 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 679096023556367 967458816 2902271491=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_499
  · exact record_block_500
  · exact record_block_501
  · exact record_block_502
  · exact record_block_503
  · exact record_block_504
  · exact record_block_505
  · exact record_block_506
  · exact record_block_507
  · exact record_block_508

theorem record_block_510 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 45273068237091 14511882240 52241083440=true := by
  decide +kernel

theorem record_block_511 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 9054613647418 72559411200 269912264440=true := by
  decide +kernel

theorem record_block_512 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 1810922729483 362797056000 1358268169440=true := by
  decide +kernel

theorem record_block_513 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 362184545896 1813985280000 6800047694440=true := by
  decide +kernel

theorem record_block_514 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 72436909179 9069926400000 34008945319440=true := by
  decide +kernel

theorem record_block_515 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 14487381835 45349632000000 170053433444440=true := by
  decide +kernel

theorem record_block_516 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 2897476367 226748160000000 850275874069440=true := by
  decide +kernel

theorem record_block_517 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 579495273 1133740800000000 4251388077194440=true := by
  decide +kernel

theorem record_block_518 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 115899054 5668704000000000 21256949092819440=true := by
  decide +kernel

theorem record_block_519 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 23179810 28343520000000000 106284754170944440=true := by
  decide +kernel

theorem record_block_520 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 4635962 141717600000000000 531423779561569440=true := by
  decide +kernel

theorem record_block_521 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 226365341185455 2902376448 8706847240=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_510
  · exact record_block_511
  · exact record_block_512
  · exact record_block_513
  · exact record_block_514
  · exact record_block_515
  · exact record_block_516
  · exact record_block_517
  · exact record_block_518
  · exact record_block_519
  · exact record_block_520

theorem record_block_522 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 15091022745697 43535646720 156723446922=true := by
  decide +kernel

theorem record_block_523 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 3018204549139 217678233600 809737809097=true := by
  decide +kernel

theorem record_block_524 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 603640909827 1088391168000 4074809619972=true := by
  decide +kernel

theorem record_block_525 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 120728181965 5441955840000 20400168674347=true := by
  decide +kernel

theorem record_block_526 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 24145636393 27209779200000 102026963946222=true := by
  decide +kernel

theorem record_block_527 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 4829127278 136048896000000 510160940305597=true := by
  decide +kernel

theorem record_block_528 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 965825455 680244480000000 2550830822102472=true := by
  decide +kernel

theorem record_block_529 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 193165091 3401222400000000 12754180231086847=true := by
  decide +kernel

theorem record_block_530 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 38633018 17006112000000000 63770927276008722=true := by
  decide +kernel

theorem record_block_531 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 7726603 85030560000000000 318854662500618097=true := by
  decide +kernel

theorem record_block_532 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 1545320 425152800000000000 1594273338623664972=true := by
  decide +kernel

theorem record_block_533 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 309064 2125764000000000000 7971366719238899347=true := by
  decide +kernel

theorem record_block_534 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 75455113728485 8707129344 26120574487=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_522
  · exact record_block_523
  · exact record_block_524
  · exact record_block_525
  · exact record_block_526
  · exact record_block_527
  · exact record_block_528
  · exact record_block_529
  · exact record_block_530
  · exact record_block_531
  · exact record_block_532
  · exact record_block_533

theorem record_block_535 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 5030340915232 130606940160 470170537368=true := by
  decide +kernel

theorem record_block_536 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 1006068183046 653034700800 2429214443068=true := by
  decide +kernel

theorem record_block_537 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 201213636609 3265173504000 12224433971568=true := by
  decide +kernel

theorem record_block_538 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 40242727321 16325867520000 61200531614068=true := by
  decide +kernel

theorem record_block_539 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 8048545464 81629337600000 306081019826568=true := by
  decide +kernel

theorem record_block_540 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 1609709092 408146688000000 1530483460889068=true := by
  decide +kernel

theorem record_block_541 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 321941818 2040733440000000 7652495666201568=true := by
  decide +kernel

theorem record_block_542 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 64388363 10203667200000000 38262556692764068=true := by
  decide +kernel

theorem record_block_543 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 12877672 51018336000000000 191312861825576568=true := by
  decide +kernel

theorem record_block_544 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 2575534 255091680000000000 956564387489639068=true := by
  decide +kernel

theorem record_block_545 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 515106 1275458400000000000 4782822015809951568=true := by
  decide +kernel

theorem record_block_546 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 103021 6377292000000000000 23914110157411514068=true := by
  decide +kernel

theorem record_block_547 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 20604 31886460000000000000 119570550865419326568=true := by
  decide +kernel

theorem record_block_548 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 25151704576161 26121388032 78361756228=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_535
  · exact record_block_536
  · exact record_block_537
  · exact record_block_538
  · exact record_block_539
  · exact record_block_540
  · exact record_block_541
  · exact record_block_542
  · exact record_block_543
  · exact record_block_544
  · exact record_block_545
  · exact record_block_546
  · exact record_block_547

theorem record_block_549 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 1676780305077 391820820480 1410511808706=true := by
  decide +kernel
#check record_block_549

theorem record_block_550 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 335356061015 1959104102400 7287644344981=true := by
  decide +kernel

theorem record_block_551 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 67071212203 9795520512000 36673307026356=true := by
  decide +kernel

theorem record_block_552 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 13414242440 48977602560000 183601620433231=true := by
  decide +kernel

theorem record_block_553 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 2682848488 244888012800000 918243187467606=true := by
  decide +kernel

theorem record_block_554 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 536569697 1224440064000000 4591451022639481=true := by
  decide +kernel

theorem record_block_555 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 107313939 6122200320000000 22957490198498856=true := by
  decide +kernel

theorem record_block_556 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 21462787 30611001600000000 114787686077795731=true := by
  decide +kernel

theorem record_block_557 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 4292557 153055008000000000 573938665474280106=true := by
  decide +kernel

theorem record_block_558 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 858511 765275040000000000 2869693562456701981=true := by
  decide +kernel

theorem record_block_559 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 171702 3826375200000000000 14348468047368811356=true := by
  decide +kernel

theorem record_block_560 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 34340 19131876000000000000 71742340471929358231=true := by
  decide +kernel

theorem record_block_561 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 6868 95659380000000000000 358711702594732092606=true := by
  decide +kernel

theorem record_block_562 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 1373 478296900000000000000 1793558513208745764481=true := by
  decide +kernel

theorem record_block_563 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 8383901525387 78364164096 235085301451=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_549
  · exact record_block_550
  · exact record_block_551
  · exact record_block_552
  · exact record_block_553
  · exact record_block_554
  · exact record_block_555
  · exact record_block_556
  · exact record_block_557
  · exact record_block_558
  · exact record_block_559
  · exact record_block_560
  · exact record_block_561
  · exact record_block_562

theorem record_block_564 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 40099941094979937851 16384 32767=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_455
  · exact record_block_456
  · exact record_block_457
  · exact record_block_458
  · exact record_block_464
  · exact record_block_471
  · exact record_block_479
  · exact record_block_488
  · exact record_block_498
  · exact record_block_509
  · exact record_block_521
  · exact record_block_534
  · exact record_block_548
  · exact record_block_563

theorem record_block_565 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 6683323515829989641 98304 262140=true := by
  decide +kernel

theorem record_block_566 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 2227774505276663213 294912 851955=true := by
  decide +kernel

theorem record_block_567 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 742591501758887737 884736 2621400=true := by
  decide +kernel

theorem record_block_568 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 247530500586295912 2654208 7929735=true := by
  decide +kernel

theorem record_block_569 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 16502033372419727 39813120 143128440=true := by
  decide +kernel

theorem record_block_570 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 3300406674483945 199065600 739496940=true := by
  decide +kernel

theorem record_block_571 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 660081334896789 995328000 3721339440=true := by
  decide +kernel

theorem record_block_572 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 132016266979357 4976640000 18630551940=true := by
  decide +kernel

theorem record_block_573 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 26403253395871 24883200000 93176614440=true := by
  decide +kernel

theorem record_block_574 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 82510166862098637 7962624 23854740=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_569
  · exact record_block_570
  · exact record_block_571
  · exact record_block_572
  · exact record_block_573

theorem record_block_575 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 5500677790806575 119439360 429778530=true := by
  decide +kernel

theorem record_block_576 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 1100135558161315 597196800 2220522405=true := by
  decide +kernel

theorem record_block_577 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 220027111632263 2985984000 11174241780=true := by
  decide +kernel

theorem record_block_578 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 44005422326452 14929920000 55942838655=true := by
  decide +kernel

theorem record_block_579 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 8801084465290 74649600000 279785823030=true := by
  decide +kernel

theorem record_block_580 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 1760216893058 373248000000 1399000744905=true := by
  decide +kernel

theorem record_block_581 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 27503388954032879 23887872 71629755=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_575
  · exact record_block_576
  · exact record_block_577
  · exact record_block_578
  · exact record_block_579
  · exact record_block_580

theorem record_block_582 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 1833559263602191 358318080 1289728800=true := by
  decide +kernel

theorem record_block_583 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 366711852720438 1791590400 6663598800=true := by
  decide +kernel

theorem record_block_584 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 73342370544087 8957952000 33532948800=true := by
  decide +kernel

theorem record_block_585 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 14668474108817 44789760000 167879698800=true := by
  decide +kernel

theorem record_block_586 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 2933694821763 223948800000 839613448800=true := by
  decide +kernel

theorem record_block_587 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 586738964352 1119744000000 4198282198800=true := by
  decide +kernel

theorem record_block_588 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 117347792870 5598720000000 20991625948800=true := by
  decide +kernel

theorem record_block_589 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 9167796318010959 71663616 214954800=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_582
  · exact record_block_583
  · exact record_block_584
  · exact record_block_585
  · exact record_block_586
  · exact record_block_587
  · exact record_block_588

theorem record_block_590 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 611186421200730 1074954240 3869579610=true := by
  decide +kernel

theorem record_block_591 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 122237284240146 5374771200 19992827985=true := by
  decide +kernel

theorem record_block_592 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 24447456848029 26873856000 100609069860=true := by
  decide +kernel

theorem record_block_593 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 4889491369605 134369280000 503690279235=true := by
  decide +kernel

theorem record_block_594 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 977898273921 671846400000 2519096326110=true := by
  decide +kernel

theorem record_block_595 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 195579654784 3359232000000 12596126560485=true := by
  decide +kernel

theorem record_block_596 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 39115930956 16796160000000 62981277732360=true := by
  decide +kernel

theorem record_block_597 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 7823186191 83980800000000 314907033591735=true := by
  decide +kernel

theorem record_block_598 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 3055932106003653 214990848 644929935=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_590
  · exact record_block_591
  · exact record_block_592
  · exact record_block_593
  · exact record_block_594
  · exact record_block_595
  · exact record_block_596
  · exact record_block_597

theorem record_block_599 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 203728807066910 3224862720 11609132040=true := by
  decide +kernel
#check record_block_599

theorem record_block_600 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 40745761413382 16124313600 59980515540=true := by
  decide +kernel

theorem record_block_601 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 8149152282676 80621568000 301837433040=true := by
  decide +kernel

theorem record_block_602 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 1629830456535 403107840000 1511122020540=true := by
  decide +kernel

theorem record_block_603 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 325966091307 2015539200000 7557544958040=true := by
  decide +kernel

theorem record_block_604 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 65193218261 10077696000000 37789659645540=true := by
  decide +kernel

theorem record_block_605 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 13038643652 50388480000000 188950233083040=true := by
  decide +kernel

theorem record_block_606 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 2607728730 251942400000000 944753100270540=true := by
  decide +kernel

theorem record_block_607 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 521545746 1259712000000000 4723767436208040=true := by
  decide +kernel

theorem record_block_608 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 1018644035334551 644972544 1934855340=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_599
  · exact record_block_600
  · exact record_block_601
  · exact record_block_602
  · exact record_block_603
  · exact record_block_604
  · exact record_block_605
  · exact record_block_606
  · exact record_block_607

theorem record_block_609 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 67909602355636 9674588160 34827789330=true := by
  decide +kernel

theorem record_block_610 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 13581920471127 48372940800 179943578205=true := by
  decide +kernel

theorem record_block_611 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 2716384094225 241864704000 905522522580=true := by
  decide +kernel

theorem record_block_612 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 543276818845 1209323520000 4533417244455=true := by
  decide +kernel

theorem record_block_613 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 108655363769 6046617600000 22672890853830=true := by
  decide +kernel

theorem record_block_614 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 21731072753 30233088000000 113370258900705=true := by
  decide +kernel

theorem record_block_615 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 4346214550 151165440000000 566857099135080=true := by
  decide +kernel

theorem record_block_616 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 869242910 755827200000000 2834291300306955=true := by
  decide +kernel

theorem record_block_617 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 173848582 3779136000000000 14171462306166330=true := by
  decide +kernel

theorem record_block_618 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 34769716 18895680000000000 70857317335463205=true := by
  decide +kernel

theorem record_block_619 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 339548011778183 1934917632 5804631555=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_609
  · exact record_block_610
  · exact record_block_611
  · exact record_block_612
  · exact record_block_613
  · exact record_block_614
  · exact record_block_615
  · exact record_block_616
  · exact record_block_617
  · exact record_block_618

theorem record_block_620 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 22636534118545 29023764480 104483761200=true := by
  decide +kernel

theorem record_block_621 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 4527306823709 145118822400 539832766200=true := by
  decide +kernel

theorem record_block_622 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 905461364741 725594112000 2716577791200=true := by
  decide +kernel

theorem record_block_623 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 181092272948 3627970560000 13600302916200=true := by
  decide +kernel

theorem record_block_624 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 36218454589 18139852800000 68018928541200=true := by
  decide +kernel

theorem record_block_625 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 7243690917 90699264000000 340112056666200=true := by
  decide +kernel

theorem record_block_626 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 1448738183 453496320000000 1700577697291200=true := by
  decide +kernel

theorem record_block_627 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 289747636 2267481600000000 8502905900416200=true := by
  decide +kernel

theorem record_block_628 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 57949527 11337408000000000 42514546916041200=true := by
  decide +kernel

theorem record_block_629 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 11589905 56687040000000000 212572751994166200=true := by
  decide +kernel

theorem record_block_630 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 2317981 283435200000000000 1062863777384791200=true := by
  decide +kernel

theorem record_block_631 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 113182670592727 5804752896 17413960200=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_620
  · exact record_block_621
  · exact record_block_622
  · exact record_block_623
  · exact record_block_624
  · exact record_block_625
  · exact record_block_626
  · exact record_block_627
  · exact record_block_628
  · exact record_block_629
  · exact record_block_630

theorem record_block_632 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 7545511372848 87071293440 313451676810=true := by
  decide +kernel

theorem record_block_633 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 1509102274569 435356467200 1619500330185=true := by
  decide +kernel

theorem record_block_634 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 301820454913 2176782336000 8149743597060=true := by
  decide +kernel

theorem record_block_635 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 60364090982 10883911680000 40800959931435=true := by
  decide +kernel

theorem record_block_636 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 12072818196 54419558400000 204057041603310=true := by
  decide +kernel

theorem record_block_637 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 2414563639 272097792000000 1020337449962685=true := by
  decide +kernel

theorem record_block_638 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 482912727 1360488960000000 5101739491759560=true := by
  decide +kernel

theorem record_block_639 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 96582545 6802444800000000 25508749700743935=true := by
  decide +kernel

theorem record_block_640 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 19316509 34012224000000000 127543800745665810=true := by
  decide +kernel

theorem record_block_641 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 3863301 170061120000000000 637719055970275185=true := by
  decide +kernel

theorem record_block_642 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 772660 850305600000000000 3188595332093322060=true := by
  decide +kernel

theorem record_block_643 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 154532 4251528000000000000 15942976712708556435=true := by
  decide +kernel

theorem record_block_644 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 37727556864242 17414258688 52241946135=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_632
  · exact record_block_633
  · exact record_block_634
  · exact record_block_635
  · exact record_block_636
  · exact record_block_637
  · exact record_block_638
  · exact record_block_639
  · exact record_block_640
  · exact record_block_641
  · exact record_block_642
  · exact record_block_643

theorem record_block_645 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 2515170457616 261213880320 940355423640=true := by
  decide +kernel

theorem record_block_646 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 503034091523 1306069401600 4858503022140=true := by
  decide +kernel

theorem record_block_647 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 100606818304 6530347008000 24449241014640=true := by
  decide +kernel

theorem record_block_648 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 20121363660 32651735040000 122402930977140=true := by
  decide +kernel

theorem record_block_649 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 4024272732 163258675200000 612171380789640=true := by
  decide +kernel
#check record_block_649

theorem record_block_650 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 804854546 816293376000000 3061013629852140=true := by
  decide +kernel

theorem record_block_651 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 160970909 4081466880000000 15305224875164640=true := by
  decide +kernel

theorem record_block_652 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 32194181 20407334400000000 76526281101727140=true := by
  decide +kernel

theorem record_block_653 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 6438836 102036672000000000 382631562234539640=true := by
  decide +kernel

theorem record_block_654 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 1287767 510183360000000000 1913157967898602140=true := by
  decide +kernel

theorem record_block_655 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 257553 2550916800000000000 9565789996218914640=true := by
  decide +kernel

theorem record_block_656 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 51510 12754584000000000000 47828950137820477140=true := by
  decide +kernel

theorem record_block_657 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 10302 63772920000000000000 239144750845828289640=true := by
  decide +kernel

theorem record_block_658 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 12575852288080 52242776064 156725903940=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_645
  · exact record_block_646
  · exact record_block_647
  · exact record_block_648
  · exact record_block_649
  · exact record_block_650
  · exact record_block_651
  · exact record_block_652
  · exact record_block_653
  · exact record_block_654
  · exact record_block_655
  · exact record_block_656
  · exact record_block_657

theorem record_block_659 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 4191950762693 156728328192 470177777355=true := by
  decide +kernel

theorem record_block_660 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 1397316920897 470184984576 1410533397600=true := by
  decide +kernel

theorem record_block_661 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 20049970547489968925 32768 65535=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_565
  · exact record_block_566
  · exact record_block_567
  · exact record_block_568
  · exact record_block_574
  · exact record_block_581
  · exact record_block_589
  · exact record_block_598
  · exact record_block_608
  · exact record_block_619
  · exact record_block_631
  · exact record_block_644
  · exact record_block_658
  · exact record_block_659
  · exact record_block_660

theorem record_block_662 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 3341661757914994820 196608 524284=true := by
  decide +kernel

theorem record_block_663 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 1113887252638331606 589824 1703923=true := by
  decide +kernel

theorem record_block_664 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 371295750879443868 1769472 5242840=true := by
  decide +kernel

theorem record_block_665 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 123765250293147956 5308416 15859591=true := by
  decide +kernel

theorem record_block_666 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 41255083431049318 15925248 47709844=true := by
  decide +kernel

theorem record_block_667 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 2750338895403287 238878720 859563618=true := by
  decide +kernel

theorem record_block_668 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 550067779080657 1194393600 4441078693=true := by
  decide +kernel

theorem record_block_669 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 110013555816131 5971968000 22348654068=true := by
  decide +kernel

theorem record_block_670 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 22002711163226 29859840000 111886530943=true := by
  decide +kernel

theorem record_block_671 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 4400542232645 149299200000 559575915318=true := by
  decide +kernel

theorem record_block_672 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 880108446529 746496000000 2798022837193=true := by
  decide +kernel

theorem record_block_673 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 13751694477016439 47775744 143260603=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_667
  · exact record_block_668
  · exact record_block_669
  · exact record_block_670
  · exact record_block_671
  · exact record_block_672

theorem record_block_674 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 916779631801095 716636160 2579477280=true := by
  decide +kernel

theorem record_block_675 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 183355926360219 3583180800 13327299280=true := by
  decide +kernel

theorem record_block_676 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 36671185272043 17915904000 67066409280=true := by
  decide +kernel

theorem record_block_677 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 7334237054408 89579520000 335761959280=true := by
  decide +kernel

theorem record_block_678 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 1466847410881 447897600000 1679239709280=true := by
  decide +kernel

theorem record_block_679 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 293369482176 2239488000000 8396628459280=true := by
  decide +kernel

theorem record_block_680 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 58673896435 11197440000000 41983572209280=true := by
  decide +kernel

theorem record_block_681 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 4583898159005479 143327232 429912880=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_674
  · exact record_block_675
  · exact record_block_676
  · exact record_block_677
  · exact record_block_678
  · exact record_block_679
  · exact record_block_680

theorem record_block_682 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 305593210600365 2149908480 7739218266=true := by
  decide +kernel

theorem record_block_683 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 61118642120073 10749542400 39985961041=true := by
  decide +kernel

theorem record_block_684 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 12223728424014 53747712000 201219674916=true := by
  decide +kernel

theorem record_block_685 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 2444745684802 268738560000 1007388244291=true := by
  decide +kernel

theorem record_block_686 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 488949136960 1343692800000 5038231091166=true := by
  decide +kernel

theorem record_block_687 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 97789827392 6718464000000 25192445325541=true := by
  decide +kernel

theorem record_block_688 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 19557965478 33592320000000 125963516497416=true := by
  decide +kernel

theorem record_block_689 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 3911593095 167961600000000 629818872356791=true := by
  decide +kernel

theorem record_block_690 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 1527966053001826 429981696 1289869711=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_682
  · exact record_block_683
  · exact record_block_684
  · exact record_block_685
  · exact record_block_686
  · exact record_block_687
  · exact record_block_688
  · exact record_block_689

theorem record_block_691 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 101864403533455 6449725440 23218441224=true := by
  decide +kernel

theorem record_block_692 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 20372880706691 32248627200 119961946324=true := by
  decide +kernel

theorem record_block_693 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 4074576141338 161243136000 603679471824=true := by
  decide +kernel

theorem record_block_694 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 814915228267 806215680000 3022267099324=true := by
  decide +kernel

theorem record_block_695 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 162983045653 4031078400000 15115205236824=true := by
  decide +kernel

theorem record_block_696 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 32596609130 20155392000000 75579895924324=true := by
  decide +kernel

theorem record_block_697 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 6519321826 100776960000000 377903349361824=true := by
  decide +kernel

theorem record_block_698 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 1303864365 503884800000000 1889520616549324=true := by
  decide +kernel

theorem record_block_699 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 260772873 2519424000000000 9447606952486824=true := by
  decide +kernel
#check record_block_699

theorem record_block_700 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 509322017667275 1289945088 3869740204=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_691
  · exact record_block_692
  · exact record_block_693
  · exact record_block_694
  · exact record_block_695
  · exact record_block_696
  · exact record_block_697
  · exact record_block_698
  · exact record_block_699

theorem record_block_701 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 33954801177818 19349176320 69656110098=true := by
  decide +kernel

theorem record_block_702 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 6790960235563 96745881600 359889902173=true := by
  decide +kernel

theorem record_block_703 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 1358192047112 483729408000 1811058862548=true := by
  decide +kernel

theorem record_block_704 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 271638409422 2418647040000 9066903664423=true := by
  decide +kernel

theorem record_block_705 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 54327681884 12093235200000 45346127673798=true := by
  decide +kernel

theorem record_block_706 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 10865536376 60466176000000 226742247720673=true := by
  decide +kernel

theorem record_block_707 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 2173107275 302330880000000 1133722847955048=true := by
  decide +kernel

theorem record_block_708 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 434621455 1511654400000000 5668625849126923=true := by
  decide +kernel

theorem record_block_709 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 86924291 7558272000000000 28343140854986298=true := by
  decide +kernel

theorem record_block_710 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 17384858 37791360000000000 141715715884283173=true := by
  decide +kernel

theorem record_block_711 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 169774005889091 3869835264 11609351683=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_701
  · exact record_block_702
  · exact record_block_703
  · exact record_block_704
  · exact record_block_705
  · exact record_block_706
  · exact record_block_707
  · exact record_block_708
  · exact record_block_709
  · exact record_block_710

theorem record_block_712 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 11318267059272 58047528960 208969116720=true := by
  decide +kernel

theorem record_block_713 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 2263653411854 290237644800 1079673769720=true := by
  decide +kernel

theorem record_block_714 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 452730682370 1451188224000 5433197034720=true := by
  decide +kernel

theorem record_block_715 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 90546136474 7255941120000 27200813359720=true := by
  decide +kernel

theorem record_block_716 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 18109227294 36279705600000 136038894984720=true := by
  decide +kernel

theorem record_block_717 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 3621845458 181398528000000 680229303109720=true := by
  decide +kernel

theorem record_block_718 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 724369091 906992640000000 3401181343734720=true := by
  decide +kernel

theorem record_block_719 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 144873818 4534963200000000 17005941546859720=true := by
  decide +kernel

theorem record_block_720 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 28974763 22674816000000000 85029742562484720=true := by
  decide +kernel

theorem record_block_721 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 5794952 113374080000000000 425148747640609720=true := by
  decide +kernel

theorem record_block_722 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 1158990 566870400000000000 2125743773031234720=true := by
  decide +kernel

theorem record_block_723 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 56591335296363 11609505792 34828186120=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_712
  · exact record_block_713
  · exact record_block_714
  · exact record_block_715
  · exact record_block_716
  · exact record_block_717
  · exact record_block_718
  · exact record_block_719
  · exact record_block_720
  · exact record_block_721
  · exact record_block_722

theorem record_block_724 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 3772755686424 174142586880 626908136586=true := by
  decide +kernel

theorem record_block_725 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 754551137284 870712934400 3239025372361=true := by
  decide +kernel

theorem record_block_726 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 150910227456 4353564672000 16299611551236=true := by
  decide +kernel

theorem record_block_727 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 30182045491 21767823360000 81602542445611=true := by
  decide +kernel

theorem record_block_728 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 6036409098 108839116800000 408117196917486=true := by
  decide +kernel

theorem record_block_729 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 1207281819 544195584000000 2040690469276861=true := by
  decide +kernel

theorem record_block_730 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 241456363 2720977920000000 10203556831073736=true := by
  decide +kernel

theorem record_block_731 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 48291272 13604889600000000 51017888640058111=true := by
  decide +kernel

theorem record_block_732 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 9658254 68024448000000000 255089547684979986=true := by
  decide +kernel

theorem record_block_733 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 1931650 340122240000000000 1275447842909589361=true := by
  decide +kernel

theorem record_block_734 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 386330 1700611200000000000 6377239319032636236=true := by
  decide +kernel

theorem record_block_735 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 77266 8503056000000000000 31886196699647870611=true := by
  decide +kernel

theorem record_block_736 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 18863778432121 34828517376 104484689431=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_724
  · exact record_block_725
  · exact record_block_726
  · exact record_block_727
  · exact record_block_728
  · exact record_block_729
  · exact record_block_730
  · exact record_block_731
  · exact record_block_732
  · exact record_block_733
  · exact record_block_734
  · exact record_block_735

theorem record_block_737 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 1257585228808 522427760640 1880725196184=true := by
  decide +kernel

theorem record_block_738 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 251517045761 2612138803200 9717080180284=true := by
  decide +kernel

theorem record_block_739 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 50303409152 13060694016000 48898855100784=true := by
  decide +kernel

theorem record_block_740 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 10060681830 65303470080000 244807729703284=true := by
  decide +kernel

theorem record_block_741 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 2012136366 326517350400000 1224352102715784=true := by
  decide +kernel

theorem record_block_742 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 402427273 1632586752000000 6122073967778284=true := by
  decide +kernel

theorem record_block_743 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 80485454 8162933760000000 30610683293090784=true := by
  decide +kernel

theorem record_block_744 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 16097090 40814668800000000 153053729919653284=true := by
  decide +kernel

theorem record_block_745 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 3219418 204073344000000000 765268963052465784=true := by
  decide +kernel

theorem record_block_746 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 643883 1020366720000000000 3826345128716528284=true := by
  decide +kernel

theorem record_block_747 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 128776 5101833600000000000 19131725957036840784=true := by
  decide +kernel

theorem record_block_748 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 25755 25509168000000000000 95658630098638403284=true := by
  decide +kernel

theorem record_block_749 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 5151 127545840000000000000 478293150806646215784=true := by
  decide +kernel
#check record_block_749

theorem record_block_750 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 6287926144040 104485552128 313454199364=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_737
  · exact record_block_738
  · exact record_block_739
  · exact record_block_740
  · exact record_block_741
  · exact record_block_742
  · exact record_block_743
  · exact record_block_744
  · exact record_block_745
  · exact record_block_746
  · exact record_block_747
  · exact record_block_748
  · exact record_block_749

theorem record_block_751 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 2095975381346 313456656384 940362729163=true := by
  decide +kernel

theorem record_block_752 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 698658460448 940369969152 2821088318560=true := by
  decide +kernel

theorem record_block_753 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 232886153482 2821109907456 8463265086751=true := by
  decide +kernel

theorem record_block_754 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 10024985273744984462 65536 131071=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_662
  · exact record_block_663
  · exact record_block_664
  · exact record_block_665
  · exact record_block_666
  · exact record_block_673
  · exact record_block_681
  · exact record_block_690
  · exact record_block_700
  · exact record_block_711
  · exact record_block_723
  · exact record_block_736
  · exact record_block_750
  · exact record_block_751
  · exact record_block_752
  · exact record_block_753

theorem record_block_755 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 1670830878957497410 393216 1048572=true := by
  decide +kernel

theorem record_block_756 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 556943626319165803 1179648 3407859=true := by
  decide +kernel

theorem record_block_757 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 185647875439721934 3538944 10485720=true := by
  decide +kernel

theorem record_block_758 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 61882625146573978 10616832 31719303=true := by
  decide +kernel

theorem record_block_759 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 20627541715524659 31850496 95420052=true := by
  decide +kernel

theorem record_block_760 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 1375169447701643 477757440 1719133794=true := by
  decide +kernel

theorem record_block_761 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 275033889540328 2388787200 8882191269=true := by
  decide +kernel

theorem record_block_762 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 55006777908065 11943936000 44697478644=true := by
  decide +kernel

theorem record_block_763 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 11001355581613 59719680000 223773915519=true := by
  decide +kernel

theorem record_block_764 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 2200271116322 298598400000 1119156099894=true := by
  decide +kernel

theorem record_block_765 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 440054223264 1492992000000 5596067021769=true := by
  decide +kernel

theorem record_block_766 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 6875847238508219 95551488 286522299=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_760
  · exact record_block_761
  · exact record_block_762
  · exact record_block_763
  · exact record_block_764
  · exact record_block_765

theorem record_block_767 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 458389815900547 1433272320 5158974240=true := by
  decide +kernel

theorem record_block_768 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 91677963180109 7166361600 26654700240=true := by
  decide +kernel

theorem record_block_769 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 18335592636021 35831808000 134133330240=true := by
  decide +kernel

theorem record_block_770 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 3667118527204 179159040000 671526480240=true := by
  decide +kernel

theorem record_block_771 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 733423705440 895795200000 3358492230240=true := by
  decide +kernel

theorem record_block_772 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 146684741088 4478976000000 16793320980240=true := by
  decide +kernel

theorem record_block_773 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 29336948217 22394880000000 83967464730240=true := by
  decide +kernel

theorem record_block_774 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 2291949079502739 286654464 859829040=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_767
  · exact record_block_768
  · exact record_block_769
  · exact record_block_770
  · exact record_block_771
  · exact record_block_772
  · exact record_block_773

theorem record_block_775 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 152796605300182 4299816960 15478495578=true := by
  decide +kernel

theorem record_block_776 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 30559321060036 21499084800 79972227153=true := by
  decide +kernel

theorem record_block_777 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 6111864212007 107495424000 402440885028=true := by
  decide +kernel

theorem record_block_778 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 1222372842401 537477120000 2014784174403=true := by
  decide +kernel

theorem record_block_779 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 244474568480 2687385600000 10076500621278=true := by
  decide +kernel

theorem record_block_780 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 48894913696 13436928000000 50385082855653=true := by
  decide +kernel

theorem record_block_781 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 9778982739 67184640000000 251927994027528=true := by
  decide +kernel

theorem record_block_782 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 1955796547 335923200000000 1259642549886903=true := by
  decide +kernel

theorem record_block_783 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 763983026500913 859963392 2579749263=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_775
  · exact record_block_776
  · exact record_block_777
  · exact record_block_778
  · exact record_block_779
  · exact record_block_780
  · exact record_block_781
  · exact record_block_782

theorem record_block_784 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 50932201766727 12899450880 46437059592=true := by
  decide +kernel

theorem record_block_785 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 10186440353345 64497254400 239924807892=true := by
  decide +kernel

theorem record_block_786 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 2037288070669 322486272000 1207363549392=true := by
  decide +kernel

theorem record_block_787 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 407457614133 1612431360000 6044557256892=true := by
  decide +kernel

theorem record_block_788 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 81491522826 8062156800000 30230525794392=true := by
  decide +kernel

theorem record_block_789 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 16298304565 40310784000000 151160368481892=true := by
  decide +kernel

theorem record_block_790 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 3259660913 201553920000000 755809581919392=true := by
  decide +kernel

theorem record_block_791 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 651932182 1007769600000000 3779055649106892=true := by
  decide +kernel

theorem record_block_792 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 130386436 5038848000000000 18895285985044392=true := by
  decide +kernel

theorem record_block_793 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 254661008833637 2579890176 7739509932=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_784
  · exact record_block_785
  · exact record_block_786
  · exact record_block_787
  · exact record_block_788
  · exact record_block_789
  · exact record_block_790
  · exact record_block_791
  · exact record_block_792

theorem record_block_794 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 16977400588909 38698352640 139312751634=true := by
  decide +kernel

theorem record_block_795 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 3395480117781 193491763200 719782550109=true := by
  decide +kernel

theorem record_block_796 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 679096023556 967458816000 3622131542484=true := by
  decide +kernel

theorem record_block_797 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 135819204711 4837294080000 18133876504359=true := by
  decide +kernel

theorem record_block_798 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 27163840942 24186470400000 90692601313734=true := by
  decide +kernel

theorem record_block_799 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 5432768188 120932352000000 453486225360609=true := by
  decide +kernel
#check record_block_799

theorem record_block_800 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 1086553637 604661760000000 2267454345594984=true := by
  decide +kernel

theorem record_block_801 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 217310727 3023308800000000 11337294946766859=true := by
  decide +kernel

theorem record_block_802 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 43462145 15116544000000000 56686497952626234=true := by
  decide +kernel

theorem record_block_803 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 8692429 75582720000000000 283432512981923109=true := by
  decide +kernel

theorem record_block_804 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 84887002944545 7739670528 23218791939=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_794
  · exact record_block_795
  · exact record_block_796
  · exact record_block_797
  · exact record_block_798
  · exact record_block_799
  · exact record_block_800
  · exact record_block_801
  · exact record_block_802
  · exact record_block_803

theorem record_block_805 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 5659133529636 116095057920 417939827760=true := by
  decide +kernel

theorem record_block_806 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 1131826705927 580475289600 2159355776760=true := by
  decide +kernel

theorem record_block_807 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 226365341185 2902376448000 10866435521760=true := by
  decide +kernel

theorem record_block_808 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 45273068237 14511882240000 54401834246760=true := by
  decide +kernel

theorem record_block_809 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 9054613647 72559411200000 272078827871760=true := by
  decide +kernel

theorem record_block_810 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 1810922729 362797056000000 1360463795996760=true := by
  decide +kernel

theorem record_block_811 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 362184545 1813985280000000 6802388636621760=true := by
  decide +kernel

theorem record_block_812 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 72436909 9069926400000000 34012012839746760=true := by
  decide +kernel

theorem record_block_813 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 14487381 45349632000000000 170060133855371760=true := by
  decide +kernel

theorem record_block_814 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 2897476 226748160000000000 850300738933496760=true := by
  decide +kernel

theorem record_block_815 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 579495 1133740800000000000 4251503764324121760=true := by
  decide +kernel

theorem record_block_816 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 28295667648181 23219011584 69656637960=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_805
  · exact record_block_806
  · exact record_block_807
  · exact record_block_808
  · exact record_block_809
  · exact record_block_810
  · exact record_block_811
  · exact record_block_812
  · exact record_block_813
  · exact record_block_814
  · exact record_block_815

theorem record_block_817 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 1886377843212 348285173760 1253821056138=true := by
  decide +kernel

theorem record_block_818 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 377275568642 1741425868800 6478075456713=true := by
  decide +kernel

theorem record_block_819 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 75455113728 8707129344000 32599347459588=true := by
  decide +kernel

theorem record_block_820 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 15091022745 43535646720000 163205707473963=true := by
  decide +kernel

theorem record_block_821 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 3018204549 217678233600000 816237507545838=true := by
  decide +kernel

theorem record_block_822 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 603640909 1088391168000000 4081396507905213=true := by
  decide +kernel

theorem record_block_823 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 120728181 5441955840000000 20407191509702088=true := by
  decide +kernel

theorem record_block_824 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 24145636 27209779200000000 102036166518686463=true := by
  decide +kernel

theorem record_block_825 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 4829127 136048896000000000 510181041563608338=true := by
  decide +kernel

theorem record_block_826 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 965825 680244480000000000 2550905416788217713=true := by
  decide +kernel

theorem record_block_827 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 193165 3401222400000000000 12754527292911264588=true := by
  decide +kernel

theorem record_block_828 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 38633 17006112000000000000 63772636673526498963=true := by
  decide +kernel

theorem record_block_829 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 9431889216060 69657034752 208970176023=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_817
  · exact record_block_818
  · exact record_block_819
  · exact record_block_820
  · exact record_block_821
  · exact record_block_822
  · exact record_block_823
  · exact record_block_824
  · exact record_block_825
  · exact record_block_826
  · exact record_block_827
  · exact record_block_828

theorem record_block_830 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 3143963072020 208971104256 626910790212=true := by
  decide +kernel

theorem record_block_831 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 1047987690673 626913312768 1880732632779=true := by
  decide +kernel

theorem record_block_832 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 349329230224 1880739938304 5642198160480=true := by
  decide +kernel

theorem record_block_833 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 116443076741 5642219814912 16926594743583=true := by
  decide +kernel

theorem record_block_834 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 38814358913 16926659444736 50779784492892=true := by
  decide +kernel

theorem record_block_835 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 5012492636872492231 131072 262143=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_755
  · exact record_block_756
  · exact record_block_757
  · exact record_block_758
  · exact record_block_759
  · exact record_block_766
  · exact record_block_774
  · exact record_block_783
  · exact record_block_793
  · exact record_block_804
  · exact record_block_816
  · exact record_block_829
  · exact record_block_830
  · exact record_block_831
  · exact record_block_832
  · exact record_block_833
  · exact record_block_834

theorem record_block_836 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 835415439478748705 786432 2097148=true := by
  decide +kernel

theorem record_block_837 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 278471813159582901 2359296 6815731=true := by
  decide +kernel

theorem record_block_838 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 92823937719860967 7077888 20971480=true := by
  decide +kernel

theorem record_block_839 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 30941312573286989 21233664 63438727=true := by
  decide +kernel

theorem record_block_840 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 10313770857762329 63700992 190840468=true := by
  decide +kernel

theorem record_block_841 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 687584723850821 955514880 3438274146=true := by
  decide +kernel

theorem record_block_842 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 137516944770164 4777574400 17764416421=true := by
  decide +kernel

theorem record_block_843 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 27503388954032 23887872000 89395127796=true := by
  decide +kernel

theorem record_block_844 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 5500677790806 119439360000 447548684671=true := by
  decide +kernel

theorem record_block_845 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 1100135558161 597196800000 2238316469046=true := by
  decide +kernel

theorem record_block_846 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 220027111632 2985984000000 11192155390921=true := by
  decide +kernel

theorem record_block_847 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 3437923619254109 191102976 573045691=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_841
  · exact record_block_842
  · exact record_block_843
  · exact record_block_844
  · exact record_block_845
  · exact record_block_846

theorem record_block_848 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 229194907950273 2866544640 10317968160=true := by
  decide +kernel

theorem record_block_849 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 45838981590054 14332723200 53309502160=true := by
  decide +kernel
#check record_block_849

theorem record_block_850 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 9167796318010 71663616000 268267172160=true := by
  decide +kernel

theorem record_block_851 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 1833559263602 358318080000 1343055522160=true := by
  decide +kernel

theorem record_block_852 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 366711852720 1791590400000 6716997272160=true := by
  decide +kernel

theorem record_block_853 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 73342370544 8957952000000 33586706022160=true := by
  decide +kernel

theorem record_block_854 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 14668474108 44789760000000 167935249772160=true := by
  decide +kernel

theorem record_block_855 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 1145974539751369 573308928 1719661360=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_848
  · exact record_block_849
  · exact record_block_850
  · exact record_block_851
  · exact record_block_852
  · exact record_block_853
  · exact record_block_854

theorem record_block_856 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 76398302650091 8599633920 30957050202=true := by
  decide +kernel

theorem record_block_857 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 15279660530018 42998169600 159944759377=true := by
  decide +kernel

theorem record_block_858 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 3055932106003 214990848000 804883305252=true := by
  decide +kernel

theorem record_block_859 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 611186421200 1074954240000 4029576034627=true := by
  decide +kernel

theorem record_block_860 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 122237284240 5374771200000 20153039681502=true := by
  decide +kernel

theorem record_block_861 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 24447456848 26873856000000 100770357915877=true := by
  decide +kernel

theorem record_block_862 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 4889491369 134369280000000 503856949087752=true := by
  decide +kernel

theorem record_block_863 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 977898273 671846400000000 2519289904947127=true := by
  decide +kernel

theorem record_block_864 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 381991513250456 1719926784 5159508367=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_856
  · exact record_block_857
  · exact record_block_858
  · exact record_block_859
  · exact record_block_860
  · exact record_block_861
  · exact record_block_862
  · exact record_block_863

theorem record_block_865 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 25466100883363 25798901760 92874296328=true := by
  decide +kernel

theorem record_block_866 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 5093220176672 128994508800 479850531028=true := by
  decide +kernel

theorem record_block_867 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 1018644035334 644972544000 2414731704528=true := by
  decide +kernel

theorem record_block_868 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 203728807066 3224862720000 12089137572028=true := by
  decide +kernel

theorem record_block_869 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 40745761413 16124313600000 60461166909528=true := by
  decide +kernel

theorem record_block_870 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 8149152282 80621568000000 302321313597028=true := by
  decide +kernel

theorem record_block_871 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 1629830456 403107840000000 1511622047034528=true := by
  decide +kernel

theorem record_block_872 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 325966091 2015539200000000 7558125714222028=true := by
  decide +kernel

theorem record_block_873 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 65193218 10077696000000000 37790644050159528=true := by
  decide +kernel

theorem record_block_874 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 127330504416818 5159780352 15479049388=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_865
  · exact record_block_866
  · exact record_block_867
  · exact record_block_868
  · exact record_block_869
  · exact record_block_870
  · exact record_block_871
  · exact record_block_872
  · exact record_block_873

theorem record_block_875 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 8488700294454 77396705280 278626034706=true := by
  decide +kernel

theorem record_block_876 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 1697740058890 386983526400 1439567845981=true := by
  decide +kernel

theorem record_block_877 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 339548011778 1934917632000 7244276902356=true := by
  decide +kernel

theorem record_block_878 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 67909602355 9674588160000 36267822184231=true := by
  decide +kernel

theorem record_block_879 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 13581920471 48372940800000 181385548593606=true := by
  decide +kernel

theorem record_block_880 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 2716384094 241864704000000 906974180640481=true := by
  decide +kernel

theorem record_block_881 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 543276818 1209323520000000 4534917340874856=true := by
  decide +kernel

theorem record_block_882 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 108655363 6046617600000000 22674633142046731=true := by
  decide +kernel

theorem record_block_883 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 21731072 30233088000000000 113373212147906106=true := by
  decide +kernel

theorem record_block_884 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 4346214 151165440000000000 566866107177202981=true := by
  decide +kernel

theorem record_block_885 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 42443501472272 15479341056 46437672451=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_875
  · exact record_block_876
  · exact record_block_877
  · exact record_block_878
  · exact record_block_879
  · exact record_block_880
  · exact record_block_881
  · exact record_block_882
  · exact record_block_883
  · exact record_block_884

theorem record_block_886 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 2829566764818 232190115840 835881249840=true := by
  decide +kernel

theorem record_block_887 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 565913352963 1160950579200 4318719790840=true := by
  decide +kernel

theorem record_block_888 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 113182670592 5804752896000 21732912495840=true := by
  decide +kernel

theorem record_block_889 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 22636534118 29023764480000 108803876020840=true := by
  decide +kernel

theorem record_block_890 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 4527306823 145118822400000 544158693645840=true := by
  decide +kernel

theorem record_block_891 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 905461364 725594112000000 2720932781770840=true := by
  decide +kernel

theorem record_block_892 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 181092272 3627970560000000 13604803222395840=true := by
  decide +kernel

theorem record_block_893 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 36218454 18139852800000000 68024155425520840=true := by
  decide +kernel

theorem record_block_894 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 7243690 90699264000000000 340120916441145840=true := by
  decide +kernel

theorem record_block_895 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 1448738 453496320000000000 1700604721519270840=true := by
  decide +kernel

theorem record_block_896 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 289747 2267481600000000000 8503023746909895840=true := by
  decide +kernel

theorem record_block_897 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 14147833824090 46438023168 139313541640=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_886
  · exact record_block_887
  · exact record_block_888
  · exact record_block_889
  · exact record_block_890
  · exact record_block_891
  · exact record_block_892
  · exact record_block_893
  · exact record_block_894
  · exact record_block_895
  · exact record_block_896

theorem record_block_898 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 4715944608030 139314069504 417941149207=true := by
  decide +kernel

theorem record_block_899 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 1571981536010 417942208512 1253823971908=true := by
  decide +kernel
#check record_block_899

theorem record_block_900 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 523993845336 1253826625536 3761472440011=true := by
  decide +kernel

theorem record_block_901 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 174664615112 3761479876608 11284417844320=true := by
  decide +kernel

theorem record_block_902 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 58221538370 11284439629824 33853254057247=true := by
  decide +kernel

theorem record_block_903 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 19407179456 33853318889472 101559762696028=true := by
  decide +kernel

theorem record_block_904 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 6469059818 101559956668416 304679288612371=true := by
  decide +kernel

theorem record_block_905 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 2506246318436246115 262144 524287=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_836
  · exact record_block_837
  · exact record_block_838
  · exact record_block_839
  · exact record_block_840
  · exact record_block_847
  · exact record_block_855
  · exact record_block_864
  · exact record_block_874
  · exact record_block_885
  · exact record_block_897
  · exact record_block_898
  · exact record_block_899
  · exact record_block_900
  · exact record_block_901
  · exact record_block_902
  · exact record_block_903
  · exact record_block_904

theorem record_block_906 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 417707719739374352 1572864 4194300=true := by
  decide +kernel

theorem record_block_907 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 139235906579791450 4718592 13631475=true := by
  decide +kernel

theorem record_block_908 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 46411968859930483 14155776 41943000=true := by
  decide +kernel

theorem record_block_909 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 15470656286643494 42467328 126877575=true := by
  decide +kernel

theorem record_block_910 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 5156885428881164 127401984 381681300=true := by
  decide +kernel

theorem record_block_911 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 343792361925410 1911029760 6876554850=true := by
  decide +kernel

theorem record_block_912 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 68758472385082 9555148800 35528866725=true := by
  decide +kernel

theorem record_block_913 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 13751694477016 47775744000 178790426100=true := by
  decide +kernel

theorem record_block_914 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 2750338895403 238878720000 895098222975=true := by
  decide +kernel

theorem record_block_915 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 550067779080 1194393600000 4476637207350=true := by
  decide +kernel

theorem record_block_916 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 110013555816 5971968000000 22384332129225=true := by
  decide +kernel

theorem record_block_917 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 1718961809627054 382205952 1146092475=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_911
  · exact record_block_912
  · exact record_block_913
  · exact record_block_914
  · exact record_block_915
  · exact record_block_916

theorem record_block_918 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 114597453975136 5733089280 20635956000=true := by
  decide +kernel

theorem record_block_919 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 22919490795027 28665446400 106619106000=true := by
  decide +kernel

theorem record_block_920 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 4583898159005 143327232000 536534856000=true := by
  decide +kernel

theorem record_block_921 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 916779631801 716636160000 2686113606000=true := by
  decide +kernel

theorem record_block_922 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 183355926360 3583180800000 13434007356000=true := by
  decide +kernel

theorem record_block_923 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 36671185272 17915904000000 67173476106000=true := by
  decide +kernel

theorem record_block_924 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 7334237054 89579520000000 335870819856000=true := by
  decide +kernel

theorem record_block_925 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 572987269875684 1146617856 3439326000=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_918
  · exact record_block_919
  · exact record_block_920
  · exact record_block_921
  · exact record_block_922
  · exact record_block_923
  · exact record_block_924

theorem record_block_926 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 38199151325045 17199267840 61914159450=true := by
  decide +kernel

theorem record_block_927 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 7639830265009 85996339200 319889823825=true := by
  decide +kernel

theorem record_block_928 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 1527966053001 429981696000 1609768145700=true := by
  decide +kernel

theorem record_block_929 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 305593210600 2149908480000 8059159755075=true := by
  decide +kernel

theorem record_block_930 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 61118642120 10749542400000 40306117801950=true := by
  decide +kernel

theorem record_block_931 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 12223728424 53747712000000 201540908036325=true := by
  decide +kernel

theorem record_block_932 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 2444745684 268738560000000 1007714859208200=true := by
  decide +kernel

theorem record_block_933 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 488949136 1343692800000000 5038584615067575=true := by
  decide +kernel

theorem record_block_934 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 190995756625228 3439853568 10319026575=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_926
  · exact record_block_927
  · exact record_block_928
  · exact record_block_929
  · exact record_block_930
  · exact record_block_931
  · exact record_block_932
  · exact record_block_933

theorem record_block_935 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 12733050441681 51597803520 185748769800=true := by
  decide +kernel

theorem record_block_936 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 2546610088336 257989017600 959701977300=true := by
  decide +kernel

theorem record_block_937 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 509322017667 1289945088000 4829468014800=true := by
  decide +kernel

theorem record_block_938 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 101864403533 6449725440000 24178298202300=true := by
  decide +kernel

theorem record_block_939 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 20372880706 32248627200000 120922449139800=true := by
  decide +kernel

theorem record_block_940 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 4074576141 161243136000000 604643203827300=true := by
  decide +kernel

theorem record_block_941 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 814915228 806215680000000 3023246977264800=true := by
  decide +kernel

theorem record_block_942 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 162983045 4031078400000000 15116265844452300=true := by
  decide +kernel

theorem record_block_943 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 32596609 20155392000000000 75581360180389800=true := by
  decide +kernel

theorem record_block_944 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 63665252208409 10319560704 30958128300=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_935
  · exact record_block_936
  · exact record_block_937
  · exact record_block_938
  · exact record_block_939
  · exact record_block_940
  · exact record_block_941
  · exact record_block_942
  · exact record_block_943

theorem record_block_945 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 4244350147227 154793410560 557252600850=true := by
  decide +kernel

theorem record_block_946 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 848870029445 773967052800 2879138437725=true := by
  decide +kernel

theorem record_block_947 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 169774005889 3869835264000 14488567622100=true := by
  decide +kernel

theorem record_block_948 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 33954801177 19349176320000 72535713543975=true := by
  decide +kernel

theorem record_block_949 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 6790960235 96745881600000 362771443153350=true := by
  decide +kernel
#check record_block_949

theorem record_block_950 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 1358192047 483729408000000 1813950091200225=true := by
  decide +kernel

theorem record_block_951 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 271638409 2418647040000000 9069843331434600=true := by
  decide +kernel

theorem record_block_952 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 54327681 12093235200000000 45349309532606475=true := by
  decide +kernel

theorem record_block_953 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 10865536 60466176000000000 226746640538465850=true := by
  decide +kernel

theorem record_block_954 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 2173107 302330880000000000 1133733295567762725=true := by
  decide +kernel

theorem record_block_955 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 21221750736136 30958682112 92875433475=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_945
  · exact record_block_946
  · exact record_block_947
  · exact record_block_948
  · exact record_block_949
  · exact record_block_950
  · exact record_block_951
  · exact record_block_952
  · exact record_block_953
  · exact record_block_954

theorem record_block_956 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 7073916912045 92876046336 278627349000=true := by
  decide +kernel

theorem record_block_957 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 2357972304015 278628139008 835883095575=true := by
  decide +kernel

theorem record_block_958 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 785990768005 835884417024 2507650335300=true := by
  decide +kernel

theorem record_block_959 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 261996922668 2507653251072 7522952054475=true := by
  decide +kernel

theorem record_block_960 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 87332307556 7522959753216 22568857212000=true := by
  decide +kernel

theorem record_block_961 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 29110769185 22568879259648 67706572684575=true := by
  decide +kernel

theorem record_block_962 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 9703589728 67706637778944 203119719102300=true := by
  decide +kernel

theorem record_block_963 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 3234529909 203119913336832 609359158355475=true := by
  decide +kernel

theorem record_block_964 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 1078176636 609359740010496 1828077476115000=true := by
  decide +kernel

theorem record_block_965 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 1253123159218123057 524288 1048575=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_906
  · exact record_block_907
  · exact record_block_908
  · exact record_block_909
  · exact record_block_910
  · exact record_block_917
  · exact record_block_925
  · exact record_block_934
  · exact record_block_944
  · exact record_block_955
  · exact record_block_956
  · exact record_block_957
  · exact record_block_958
  · exact record_block_959
  · exact record_block_960
  · exact record_block_961
  · exact record_block_962
  · exact record_block_963
  · exact record_block_964

theorem record_block_966 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 208853859869687176 3145728 8388604=true := by
  decide +kernel

theorem record_block_967 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 69617953289895725 9437184 27262963=true := by
  decide +kernel

theorem record_block_968 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 23205984429965241 28311552 83886040=true := by
  decide +kernel

theorem record_block_969 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 7735328143321747 84934656 253755271=true := by
  decide +kernel

theorem record_block_970 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 2578442714440582 254803968 763362964=true := by
  decide +kernel

theorem record_block_971 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 859480904813527 764411904 2292186043=true := by
  decide +kernel

theorem record_block_972 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 57298726987568 11466178560 41271931680=true := by
  decide +kernel

theorem record_block_973 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 11459745397513 57330892800 213238313680=true := by
  decide +kernel

theorem record_block_974 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 2291949079502 286654464000 1073070223680=true := by
  decide +kernel

theorem record_block_975 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 458389815900 1433272320000 5372229773680=true := by
  decide +kernel

theorem record_block_976 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 91677963180 7166361600000 26868027523680=true := by
  decide +kernel

theorem record_block_977 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 18335592636 35831808000000 134347016273680=true := by
  decide +kernel

theorem record_block_978 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 3667118527 179159040000000 671741960023680=true := by
  decide +kernel

theorem record_block_979 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 286493634937842 2293235712 6878655280=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_972
  · exact record_block_973
  · exact record_block_974
  · exact record_block_975
  · exact record_block_976
  · exact record_block_977
  · exact record_block_978

theorem record_block_980 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 19099575662522 34398535680 123828377946=true := by
  decide +kernel

theorem record_block_981 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 3819915132504 171992678400 639779952721=true := by
  decide +kernel

theorem record_block_982 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 763983026500 859963392000 3219537826596=true := by
  decide +kernel

theorem record_block_983 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 152796605300 4299816960000 16118327195971=true := by
  decide +kernel

theorem record_block_984 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 30559321060 21499084800000 80612274042846=true := by
  decide +kernel

theorem record_block_985 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 6111864212 107495424000000 403082008277221=true := by
  decide +kernel

theorem record_block_986 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 1222372842 537477120000000 2015430679449096=true := by
  decide +kernel

theorem record_block_987 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 244474568 2687385600000000 10077174035308471=true := by
  decide +kernel

theorem record_block_988 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 95497878312614 6879707136 20638062991=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_980
  · exact record_block_981
  · exact record_block_982
  · exact record_block_983
  · exact record_block_984
  · exact record_block_985
  · exact record_block_986
  · exact record_block_987

theorem record_block_989 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 6366525220840 103195607040 371497716744=true := by
  decide +kernel

theorem record_block_990 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 1273305044168 515978035200 1919404869844=true := by
  decide +kernel

theorem record_block_991 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 254661008833 2579890176000 9658940635344=true := by
  decide +kernel

theorem record_block_992 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 50932201766 12899450880000 48356619462844=true := by
  decide +kernel

theorem record_block_993 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 10186440353 64497254400000 241845013600344=true := by
  decide +kernel

theorem record_block_994 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 2037288070 322486272000000 1209286984287844=true := by
  decide +kernel

theorem record_block_995 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 407457614 1612431360000000 6046496837725344=true := by
  decide +kernel

theorem record_block_996 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 81491522 8062156800000000 30232546104912844=true := by
  decide +kernel

theorem record_block_997 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 16298304 40310784000000000 151162792440850344=true := by
  decide +kernel

theorem record_block_998 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 31832626104204 20639121408 61916286124=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_989
  · exact record_block_990
  · exact record_block_991
  · exact record_block_992
  · exact record_block_993
  · exact record_block_994
  · exact record_block_995
  · exact record_block_996
  · exact record_block_997

theorem record_block_999 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 10610875368068 61917364224 185750955523=true := by
  decide +kernel
#check record_block_999

theorem record_block_1000 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 3536958456022 185752092672 557254963720=true := by
  decide +kernel

theorem record_block_1001 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 1178986152007 557256278016 1671766988311=true := by
  decide +kernel

theorem record_block_1002 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 392995384002 1671768834048 5015303062084=true := by
  decide +kernel

theorem record_block_1003 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 130998461334 5015306502144 15045911283403=true := by
  decide +kernel

theorem record_block_1004 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 43666153778 15045919506432 45137735947360=true := by
  decide +kernel

theorem record_block_1005 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 14555384592 45137758519296 135413209939231=true := by
  decide +kernel

theorem record_block_1006 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 4851794864 135413275557888 406239631914844=true := by
  decide +kernel

theorem record_block_1007 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 1617264954 406239826673664 1218718897841683=true := by
  decide +kernel

theorem record_block_1008 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 539088318 1218719480020992 3656156695622200=true := by
  decide +kernel

theorem record_block_1009 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 179696106 3656158440062976 10968470088963751=true := by
  decide +kernel

theorem record_block_1010 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 626561579609061528 1048576 2097151=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_966
  · exact record_block_967
  · exact record_block_968
  · exact record_block_969
  · exact record_block_970
  · exact record_block_971
  · exact record_block_979
  · exact record_block_988
  · exact record_block_998
  · exact record_block_999
  · exact record_block_1000
  · exact record_block_1001
  · exact record_block_1002
  · exact record_block_1003
  · exact record_block_1004
  · exact record_block_1005
  · exact record_block_1006
  · exact record_block_1007
  · exact record_block_1008
  · exact record_block_1009

theorem record_block_1011 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 104426929934843588 6291456 16777212=true := by
  decide +kernel

theorem record_block_1012 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 34808976644947862 18874368 54525939=true := by
  decide +kernel

theorem record_block_1013 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 11602992214982620 56623104 167772120=true := by
  decide +kernel

theorem record_block_1014 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 3867664071660873 169869312 507510663=true := by
  decide +kernel

theorem record_block_1015 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 1289221357220291 509607936 1526726292=true := by
  decide +kernel

theorem record_block_1016 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 429740452406763 1528823808 4584373179=true := by
  decide +kernel

theorem record_block_1017 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 28649363493784 22932357120 82543883040=true := by
  decide +kernel

theorem record_block_1018 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 5729872698756 114661785600 426476729040=true := by
  decide +kernel

theorem record_block_1019 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 1145974539751 573308928000 2146140959040=true := by
  decide +kernel

theorem record_block_1020 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 229194907950 2866544640000 10744462109040=true := by
  decide +kernel

theorem record_block_1021 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 45838981590 14332723200000 53736067859040=true := by
  decide +kernel

theorem record_block_1022 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 9167796318 71663616000000 268694096609040=true := by
  decide +kernel

theorem record_block_1023 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 1833559263 358318080000000 1343484240359040=true := by
  decide +kernel

theorem record_block_1024 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 143246817468921 4586471424 13757313840=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1017
  · exact record_block_1018
  · exact record_block_1019
  · exact record_block_1020
  · exact record_block_1021
  · exact record_block_1022
  · exact record_block_1023

theorem record_block_1025 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 9549787831261 68797071360 247656814938=true := by
  decide +kernel

theorem record_block_1026 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 1909957566252 343985356800 1279560210513=true := by
  decide +kernel

theorem record_block_1027 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 381991513250 1719926784000 6439077188388=true := by
  decide +kernel

theorem record_block_1028 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 76398302650 8599633920000 32236662077763=true := by
  decide +kernel

theorem record_block_1029 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 15279660530 42998169600000 161224586524638=true := by
  decide +kernel

theorem record_block_1030 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 3055932106 214990848000000 806164208759013=true := by
  decide +kernel

theorem record_block_1031 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 611186421 1074954240000000 4030862319930888=true := by
  decide +kernel

theorem record_block_1032 : checkCanonical recordPredicate [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 122237284 5374771200000000 20154352875790263=true := by
  decide +kernel

theorem record_block_1033 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 47748939156307 13759414272 41276135823=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1025
  · exact record_block_1026
  · exact record_block_1027
  · exact record_block_1028
  · exact record_block_1029
  · exact record_block_1030
  · exact record_block_1031
  · exact record_block_1032

theorem record_block_1034 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 15916313052102 41278242816 123832601772=true := by
  decide +kernel

theorem record_block_1035 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 5305437684034 123834728448 371501999619=true := by
  decide +kernel

theorem record_block_1036 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 1768479228011 371504185344 1114510193160=true := by
  decide +kernel

theorem record_block_1037 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 589493076003 1114512556032 3343534773783=true := by
  decide +kernel

theorem record_block_1038 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 196497692001 3343537668096 10030608515652=true := by
  decide +kernel

theorem record_block_1039 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 65499230667 10030613004288 30091829741259=true := by
  decide +kernel

theorem record_block_1040 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 21833076889 30091839012864 90275493418080=true := by
  decide +kernel

theorem record_block_1041 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 7277692296 90275517038592 270826484448543=true := by
  decide +kernel

theorem record_block_1042 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 2425897432 270826551115776 812479457539932=true := by
  decide +kernel

theorem record_block_1043 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 808632477 812479653347328 2437438376814099=true := by
  decide +kernel

theorem record_block_1044 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 269544159 2437438960041984 7312315134636600=true := by
  decide +kernel

theorem record_block_1045 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 89848053 7312316880125952 21936945408104103=true := by
  decide +kernel

theorem record_block_1046 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 29949351 21936950640377856 65810836228506612=true := by
  decide +kernel

theorem record_block_1047 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 313280789804530764 2097152 4194303=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1011
  · exact record_block_1012
  · exact record_block_1013
  · exact record_block_1014
  · exact record_block_1015
  · exact record_block_1016
  · exact record_block_1024
  · exact record_block_1033
  · exact record_block_1034
  · exact record_block_1035
  · exact record_block_1036
  · exact record_block_1037
  · exact record_block_1038
  · exact record_block_1039
  · exact record_block_1040
  · exact record_block_1041
  · exact record_block_1042
  · exact record_block_1043
  · exact record_block_1044
  · exact record_block_1045
  · exact record_block_1046

theorem record_block_1048 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 52213464967421794 12582912 33554428=true := by
  decide +kernel

theorem record_block_1049 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 17404488322473931 37748736 109051891=true := by
  decide +kernel
#check record_block_1049

theorem record_block_1050 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 5801496107491310 113246208 335544280=true := by
  decide +kernel

theorem record_block_1051 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 1933832035830436 339738624 1015021447=true := by
  decide +kernel

theorem record_block_1052 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 644610678610145 1019215872 3053452948=true := by
  decide +kernel

theorem record_block_1053 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 214870226203381 3057647616 9168747451=true := by
  decide +kernel

theorem record_block_1054 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 71623408734460 9172942848 27514630960=true := by
  decide +kernel

theorem record_block_1055 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 23874469578153 27518828544 82552281487=true := by
  decide +kernel

theorem record_block_1056 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 7958156526051 82556485632 247665233068=true := by
  decide +kernel

theorem record_block_1057 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 2652718842017 247669456896 743004087811=true := by
  decide +kernel

theorem record_block_1058 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 884239614005 743008370688 2229020652040=true := by
  decide +kernel

theorem record_block_1059 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 294746538001 2229025112064 6687070344727=true := by
  decide +kernel

theorem record_block_1060 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 98248846000 6687075336192 20061219422788=true := by
  decide +kernel

theorem record_block_1061 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 32749615333 20061226008576 60183666656971=true := by
  decide +kernel

theorem record_block_1062 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 10916538444 60183678025728 180551008359520=true := by
  decide +kernel

theorem record_block_1063 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 3638846148 180551034077184 541653033467167=true := by
  decide +kernel

theorem record_block_1064 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 1212948716 541653102231552 1624959108790108=true := by
  decide +kernel

theorem record_block_1065 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 404316238 1624959306694656 4874877334758931=true := by
  decide +kernel

theorem record_block_1066 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 134772079 4874877920083968 14624632012665400=true := by
  decide +kernel

theorem record_block_1067 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 44924026 14624633760251904 43873896046384807=true := by
  decide +kernel

theorem record_block_1068 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 14974675 43873901280755712 131621688147543028=true := by
  decide +kernel

theorem record_block_1069 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 4991558 131621703842267136 394865064451017691=true := by
  decide +kernel

theorem record_block_1070 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 156640394902265382 4194304 8388607=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1048
  · exact record_block_1049
  · exact record_block_1050
  · exact record_block_1051
  · exact record_block_1052
  · exact record_block_1053
  · exact record_block_1054
  · exact record_block_1055
  · exact record_block_1056
  · exact record_block_1057
  · exact record_block_1058
  · exact record_block_1059
  · exact record_block_1060
  · exact record_block_1061
  · exact record_block_1062
  · exact record_block_1063
  · exact record_block_1064
  · exact record_block_1065
  · exact record_block_1066
  · exact record_block_1067
  · exact record_block_1068
  · exact record_block_1069

theorem record_block_1071 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 26106732483710897 25165824 67108860=true := by
  decide +kernel

theorem record_block_1072 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 8702244161236965 75497472 218103795=true := by
  decide +kernel

theorem record_block_1073 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 2900748053745655 226492416 671088600=true := by
  decide +kernel

theorem record_block_1074 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 966916017915218 679477248 2030043015=true := by
  decide +kernel

theorem record_block_1075 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 322305339305072 2038431744 6106906260=true := by
  decide +kernel

theorem record_block_1076 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 107435113101690 6115295232 18337495995=true := by
  decide +kernel

theorem record_block_1077 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 35811704367230 18345885696 55029265200=true := by
  decide +kernel

theorem record_block_1078 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 11937234789076 55037657088 165104572815=true := by
  decide +kernel

theorem record_block_1079 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 3979078263025 165112971264 495330495660=true := by
  decide +kernel

theorem record_block_1080 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 1326359421008 495338913792 1486008264195=true := by
  decide +kernel

theorem record_block_1081 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 442119807002 1486016741376 4458041569800=true := by
  decide +kernel

theorem record_block_1082 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 147373269000 4458050224128 13374141486615=true := by
  decide +kernel

theorem record_block_1083 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 49124423000 13374150672384 40122441237060=true := by
  decide +kernel

theorem record_block_1084 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 16374807666 40122452017152 120367340488395=true := by
  decide +kernel

theorem record_block_1085 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 5458269222 120367356051456 361102038242400=true := by
  decide +kernel

theorem record_block_1086 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 1819423074 361102068154368 1083306131504415=true := by
  decide +kernel

theorem record_block_1087 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 606474358 1083306204463104 3249918411290460=true := by
  decide +kernel

theorem record_block_1088 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 202158119 3249918613389312 9749755250648595=true := by
  decide +kernel

theorem record_block_1089 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 67386039 9749755840167936 29249265768723000=true := by
  decide +kernel

theorem record_block_1090 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 22462013 29249267520503808 87747797322946215=true := by
  decide +kernel

theorem record_block_1091 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 7487337 87747802561511424 263243391985615860=true := by
  decide +kernel

theorem record_block_1092 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 2495779 263243407684534272 789730175973624795=true := by
  decide +kernel

theorem record_block_1093 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 23 831926 789730223053602816 2369190527937651600=true := by
  decide +kernel

theorem record_block_1094 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 23 78320197451132691 8388608 16777215=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1071
  · exact record_block_1072
  · exact record_block_1073
  · exact record_block_1074
  · exact record_block_1075
  · exact record_block_1076
  · exact record_block_1077
  · exact record_block_1078
  · exact record_block_1079
  · exact record_block_1080
  · exact record_block_1081
  · exact record_block_1082
  · exact record_block_1083
  · exact record_block_1084
  · exact record_block_1085
  · exact record_block_1086
  · exact record_block_1087
  · exact record_block_1088
  · exact record_block_1089
  · exact record_block_1090
  · exact record_block_1091
  · exact record_block_1092
  · exact record_block_1093

theorem record_block_1095 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 13053366241855448 50331648 134217724=true := by
  decide +kernel

theorem record_block_1096 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 4351122080618482 150994944 436207603=true := by
  decide +kernel

theorem record_block_1097 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 1450374026872827 452984832 1342177240=true := by
  decide +kernel

theorem record_block_1098 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 483458008957609 1358954496 4060086151=true := by
  decide +kernel

theorem record_block_1099 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 161152669652536 4076863488 12213812884=true := by
  decide +kernel
#check record_block_1099

theorem record_block_1100 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 53717556550845 12230590464 36674993083=true := by
  decide +kernel

theorem record_block_1101 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 17905852183615 36691771392 110058533680=true := by
  decide +kernel

theorem record_block_1102 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 5968617394538 110075314176 330209155471=true := by
  decide +kernel

theorem record_block_1103 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 1989539131512 330225942528 990661020844=true := by
  decide +kernel

theorem record_block_1104 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 663179710504 990677827584 2972016616963=true := by
  decide +kernel

theorem record_block_1105 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 221059903501 2972033482752 8916083405320=true := by
  decide +kernel

theorem record_block_1106 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 73686634500 8916100448256 26748283770391=true := by
  decide +kernel

theorem record_block_1107 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 24562211500 26748301344768 80244884865604=true := by
  decide +kernel

theorem record_block_1108 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 8187403833 80244904034304 240734688151243=true := by
  decide +kernel

theorem record_block_1109 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 2729134611 240734712102912 722204098008160=true := by
  decide +kernel

theorem record_block_1110 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 909711537 722204136308736 2166612327578911=true := by
  decide +kernel

theorem record_block_1111 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 303237179 2166612408926208 6499837016291164=true := by
  decide +kernel

theorem record_block_1112 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 101079059 6499837226778624 19499511082427923=true := by
  decide +kernel

theorem record_block_1113 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 33693019 19499511680335872 58498533280838200=true := by
  decide +kernel

theorem record_block_1114 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 11231006 58498535041007616 175495599876069031=true := by
  decide +kernel

theorem record_block_1115 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 3743668 175495605123022848 526486799661761524=true := by
  decide +kernel

theorem record_block_1116 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 1247889 526486815369068544 1579460399018839003=true := by
  decide +kernel

theorem record_block_1117 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 23 415963 1579460446107205632 4738381197090071440=true := by
  decide +kernel

theorem record_block_1118 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 24 138654 4738381338321616896 14215143591303768751=true := by
  decide +kernel

theorem record_block_1119 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 24 39160098725566345 16777216 33554431=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1095
  · exact record_block_1096
  · exact record_block_1097
  · exact record_block_1098
  · exact record_block_1099
  · exact record_block_1100
  · exact record_block_1101
  · exact record_block_1102
  · exact record_block_1103
  · exact record_block_1104
  · exact record_block_1105
  · exact record_block_1106
  · exact record_block_1107
  · exact record_block_1108
  · exact record_block_1109
  · exact record_block_1110
  · exact record_block_1111
  · exact record_block_1112
  · exact record_block_1113
  · exact record_block_1114
  · exact record_block_1115
  · exact record_block_1116
  · exact record_block_1117
  · exact record_block_1118

theorem record_block_1120 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 6526683120927724 100663296 268435452=true := by
  decide +kernel

theorem record_block_1121 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 2175561040309241 301989888 872415219=true := by
  decide +kernel

theorem record_block_1122 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 725187013436413 905969664 2684354520=true := by
  decide +kernel

theorem record_block_1123 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 241729004478804 2717908992 8120172423=true := by
  decide +kernel

theorem record_block_1124 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 80576334826268 8153726976 24427626132=true := by
  decide +kernel

theorem record_block_1125 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 26858778275422 24461180928 73349987259=true := by
  decide +kernel

theorem record_block_1126 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 8952926091807 73383542784 220117070640=true := by
  decide +kernel

theorem record_block_1127 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 2984308697269 220150628352 660418320783=true := by
  decide +kernel

theorem record_block_1128 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 994769565756 660451885056 1981322071212=true := by
  decide +kernel

theorem record_block_1129 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 331589855252 1981355655168 5944033322499=true := by
  decide +kernel

theorem record_block_1130 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 110529951750 5944066965504 17832167076360=true := by
  decide +kernel

theorem record_block_1131 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 36843317250 17832200896512 53496568337943=true := by
  decide +kernel

theorem record_block_1132 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 12281105750 53496602689536 160489772122692=true := by
  decide +kernel

theorem record_block_1133 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 4093701916 160489808068608 481469383476939=true := by
  decide +kernel

theorem record_block_1134 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 1364567305 481469424205824 1444408217539680=true := by
  decide +kernel

theorem record_block_1135 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 454855768 1444408272617472 4333224719727903=true := by
  decide +kernel

theorem record_block_1136 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 151618589 4333224817852416 12999674226292572=true := by
  decide +kernel

theorem record_block_1137 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 50539529 12999674453557248 38999022745986579=true := by
  decide +kernel

theorem record_block_1138 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 16846509 38999023360671744 116997068305068600=true := by
  decide +kernel

theorem record_block_1139 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 5615503 116997070082015232 350991204982314663=true := by
  decide +kernel

theorem record_block_1140 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 1871834 350991210246045696 1052973615014052852=true := by
  decide +kernel

theorem record_block_1141 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 623944 1052973630738137088 3158920845109267419=true := by
  decide +kernel

theorem record_block_1142 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 23 207981 3158920892214411264 9476762535394911120=true := by
  decide +kernel

theorem record_block_1143 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 24 69327 9476762676643233792 28430287606251842223=true := by
  decide +kernel

theorem record_block_1144 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 25 23109 28430288029929701376 85290862818822635532=true := by
  decide +kernel

theorem record_block_1145 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 25 19580049362783172 33554432 67108863=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1120
  · exact record_block_1121
  · exact record_block_1122
  · exact record_block_1123
  · exact record_block_1124
  · exact record_block_1125
  · exact record_block_1126
  · exact record_block_1127
  · exact record_block_1128
  · exact record_block_1129
  · exact record_block_1130
  · exact record_block_1131
  · exact record_block_1132
  · exact record_block_1133
  · exact record_block_1134
  · exact record_block_1135
  · exact record_block_1136
  · exact record_block_1137
  · exact record_block_1138
  · exact record_block_1139
  · exact record_block_1140
  · exact record_block_1141
  · exact record_block_1142
  · exact record_block_1143
  · exact record_block_1144

theorem record_block_1146 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 3263341560463862 201326592 536870908=true := by
  decide +kernel

theorem record_block_1147 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 1087780520154620 603979776 1744830451=true := by
  decide +kernel

theorem record_block_1148 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 362593506718206 1811939328 5368709080=true := by
  decide +kernel

theorem record_block_1149 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 120864502239402 5435817984 16240344967=true := by
  decide +kernel
#check record_block_1149

theorem record_block_1150 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 40288167413134 16307453952 48855252628=true := by
  decide +kernel

theorem record_block_1151 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 13429389137711 48922361856 146699975611=true := by
  decide +kernel

theorem record_block_1152 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 4476463045903 146767085568 440234144560=true := by
  decide +kernel

theorem record_block_1153 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 1492154348634 440301256704 1320836651407=true := by
  decide +kernel

theorem record_block_1154 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 497384782878 1320903770112 3962644171948=true := by
  decide +kernel

theorem record_block_1155 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 165794927626 3962711310336 11888066733571=true := by
  decide +kernel

theorem record_block_1156 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 55264975875 11888133931008 35664334418440=true := by
  decide +kernel

theorem record_block_1157 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 18421658625 35664401793024 106993137473047=true := by
  decide +kernel

theorem record_block_1158 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 6140552875 106993205379072 320979546636868=true := by
  decide +kernel

theorem record_block_1159 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 2046850958 320979616137216 962938774128331=true := by
  decide +kernel

theorem record_block_1160 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 682283652 962938848411648 2888816456602720=true := by
  decide +kernel

theorem record_block_1161 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 227427884 2888816545234944 8666449504025887=true := by
  decide +kernel

theorem record_block_1162 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 75809294 8666449635704832 25999348646295388=true := by
  decide +kernel

theorem record_block_1163 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 25269764 25999348907114496 77998046073103891=true := by
  decide +kernel

theorem record_block_1164 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 8423254 77998046721343488 233994138353529400=true := by
  decide +kernel

theorem record_block_1165 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 2807751 233994140164030464 701982415194805927=true := by
  decide +kernel

theorem record_block_1166 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 935917 701982420492091392 2105947245718635508=true := by
  decide +kernel

theorem record_block_1167 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 311972 2105947261476274176 6317841737290124251=true := by
  decide +kernel

theorem record_block_1168 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 23 103990 6317841784428822528 18953525212004590480=true := by
  decide +kernel

theorem record_block_1169 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 24 34663 18953525353286467584 56860575636147989167=true := by
  decide +kernel

theorem record_block_1170 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 25 11554 56860576059859402752 170581726908578185228=true := by
  decide +kernel

theorem record_block_1171 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 26 3851 170581728179578208256 511745180725868773411=true := by
  decide +kernel

theorem record_block_1172 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 26 9790024681391586 67108864 134217727=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1146
  · exact record_block_1147
  · exact record_block_1148
  · exact record_block_1149
  · exact record_block_1150
  · exact record_block_1151
  · exact record_block_1152
  · exact record_block_1153
  · exact record_block_1154
  · exact record_block_1155
  · exact record_block_1156
  · exact record_block_1157
  · exact record_block_1158
  · exact record_block_1159
  · exact record_block_1160
  · exact record_block_1161
  · exact record_block_1162
  · exact record_block_1163
  · exact record_block_1164
  · exact record_block_1165
  · exact record_block_1166
  · exact record_block_1167
  · exact record_block_1168
  · exact record_block_1169
  · exact record_block_1170
  · exact record_block_1171

theorem record_block_1173 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 1631670780231931 402653184 1073741820=true := by
  decide +kernel

theorem record_block_1174 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 543890260077310 1207959552 3489660915=true := by
  decide +kernel

theorem record_block_1175 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 181296753359103 3623878656 10737418200=true := by
  decide +kernel

theorem record_block_1176 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 60432251119701 10871635968 32480690055=true := by
  decide +kernel

theorem record_block_1177 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 20144083706567 32614907904 97710505620=true := by
  decide +kernel

theorem record_block_1178 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 6714694568855 97844723712 293399952315=true := by
  decide +kernel

theorem record_block_1179 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 2238231522951 293534171136 880468292400=true := by
  decide +kernel

theorem record_block_1180 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 746077174317 880602513408 2641673312655=true := by
  decide +kernel

theorem record_block_1181 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 248692391439 2641807540224 7925288373420=true := by
  decide +kernel

theorem record_block_1182 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 82897463813 7925422620672 23776133555715=true := by
  decide +kernel

theorem record_block_1183 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 27632487937 23776267862016 71328669102600=true := by
  decide +kernel

theorem record_block_1184 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 9210829312 71328803586048 213986275743255=true := by
  decide +kernel

theorem record_block_1185 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 3070276437 213986410758144 641959095665220=true := by
  decide +kernel

theorem record_block_1186 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 1023425479 641959232274432 1925877555431115=true := by
  decide +kernel

theorem record_block_1187 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 341141826 1925877696823296 5777632934728800=true := by
  decide +kernel

theorem record_block_1188 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 113713942 5777633090469888 17332899072621855=true := by
  decide +kernel

theorem record_block_1189 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 37904647 17332899271409664 51998697486301020=true := by
  decide +kernel

theorem record_block_1190 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 12634882 51998697814228992 155996092727338515=true := by
  decide +kernel

theorem record_block_1191 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 4211627 155996093442686976 467988278450451000=true := by
  decide +kernel

theorem record_block_1192 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 1403875 467988280328060928 1403964835619788455=true := by
  decide +kernel

theorem record_block_1193 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 467958 1403964840984182784 4211894507127800820=true := by
  decide +kernel

theorem record_block_1194 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 155986 4211894522952548352 12635683521651837915=true := by
  decide +kernel

theorem record_block_1195 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 23 51995 12635683568857645056 37907050565223949200=true := by
  decide +kernel

theorem record_block_1196 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 24 17331 37907050706572935168 113721151695940283055=true := by
  decide +kernel

theorem record_block_1197 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 25 5777 113721152119718805504 341163455088089284620=true := by
  decide +kernel

theorem record_block_1198 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 26 1925 341163456359156416512 1023490365264536289315=true := by
  decide +kernel

theorem record_block_1199 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 27 641 1023490369077469249536 3070471095793877303400=true := by
  decide +kernel
#check record_block_1199

theorem record_block_1200 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 27 4895012340695793 134217728 268435455=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1173
  · exact record_block_1174
  · exact record_block_1175
  · exact record_block_1176
  · exact record_block_1177
  · exact record_block_1178
  · exact record_block_1179
  · exact record_block_1180
  · exact record_block_1181
  · exact record_block_1182
  · exact record_block_1183
  · exact record_block_1184
  · exact record_block_1185
  · exact record_block_1186
  · exact record_block_1187
  · exact record_block_1188
  · exact record_block_1189
  · exact record_block_1190
  · exact record_block_1191
  · exact record_block_1192
  · exact record_block_1193
  · exact record_block_1194
  · exact record_block_1195
  · exact record_block_1196
  · exact record_block_1197
  · exact record_block_1198
  · exact record_block_1199

theorem record_block_1201 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 815835390115965 805306368 2147483644=true := by
  decide +kernel

theorem record_block_1202 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 271945130038655 2415919104 6979321843=true := by
  decide +kernel

theorem record_block_1203 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 90648376679551 7247757312 21474836440=true := by
  decide +kernel

theorem record_block_1204 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 30216125559850 21743271936 64961380231=true := by
  decide +kernel

theorem record_block_1205 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 10072041853283 65229815808 195421011604=true := by
  decide +kernel

theorem record_block_1206 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 3357347284427 195689447424 586799905723=true := by
  decide +kernel

theorem record_block_1207 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 1119115761475 587068342272 1760936588080=true := by
  decide +kernel

theorem record_block_1208 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 373038587158 1761205026816 5283346635151=true := by
  decide +kernel

theorem record_block_1209 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 124346195719 5283615080448 15850576776364=true := by
  decide +kernel

theorem record_block_1210 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 41448731906 15850845241344 47552267200003=true := by
  decide +kernel

theorem record_block_1211 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 13816243968 47552535724032 142657338470920=true := by
  decide +kernel

theorem record_block_1212 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 4605414656 142657607172096 427972552283671=true := by
  decide +kernel

theorem record_block_1213 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 1535138218 427972821516288 1283918193721924=true := by
  decide +kernel

theorem record_block_1214 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 511712739 1283918464548864 3851755118036683=true := by
  decide +kernel

theorem record_block_1215 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 170570913 3851755393646592 11555265890980960=true := by
  decide +kernel

theorem record_block_1216 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 56856971 11555266180939776 34665798209813791=true := by
  decide +kernel

theorem record_block_1217 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 18952323 34665798542819328 103997395166312284=true := by
  decide +kernel

theorem record_block_1218 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 6317441 103997395628457984 311992186035807763=true := by
  decide +kernel

theorem record_block_1219 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 2105813 311992186885373952 935976558644294200=true := by
  decide +kernel

theorem record_block_1220 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 701937 935976560656121856 2807929676469753511=true := by
  decide +kernel

theorem record_block_1221 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 233979 2807929681968365568 8423789029946131444=true := by
  decide +kernel

theorem record_block_1222 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 77993 8423789045905096704 25271367090375265243=true := by
  decide +kernel

theorem record_block_1223 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 23 25997 25271367137715290112 75814101271662666640=true := by
  decide +kernel

theorem record_block_1224 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 24 8665 75814101413145870336 227442303815524870831=true := by
  decide +kernel

theorem record_block_1225 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 25 2888 227442304239437611008 682326911447111483404=true := by
  decide +kernel

theorem record_block_1226 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 26 962 682326912718312833024 2046980734341871321123=true := by
  decide +kernel

theorem record_block_1227 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 27 320 2046980738154938499072 6140942203026150834280=true := by
  decide +kernel

theorem record_block_1228 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 28 106 6140942214464815497216 18422826609078989373751=true := by
  decide +kernel

theorem record_block_1229 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 28 2447506170347896 268435456 536870911=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1201
  · exact record_block_1202
  · exact record_block_1203
  · exact record_block_1204
  · exact record_block_1205
  · exact record_block_1206
  · exact record_block_1207
  · exact record_block_1208
  · exact record_block_1209
  · exact record_block_1210
  · exact record_block_1211
  · exact record_block_1212
  · exact record_block_1213
  · exact record_block_1214
  · exact record_block_1215
  · exact record_block_1216
  · exact record_block_1217
  · exact record_block_1218
  · exact record_block_1219
  · exact record_block_1220
  · exact record_block_1221
  · exact record_block_1222
  · exact record_block_1223
  · exact record_block_1224
  · exact record_block_1225
  · exact record_block_1226
  · exact record_block_1227
  · exact record_block_1228

theorem record_block_1230 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 407917695057982 1610612736 4294967292=true := by
  decide +kernel

theorem record_block_1231 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 135972565019327 4831838208 13958643699=true := by
  decide +kernel

theorem record_block_1232 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 45324188339775 14495514624 42949672920=true := by
  decide +kernel

theorem record_block_1233 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 15108062779925 43486543872 129922760583=true := by
  decide +kernel

theorem record_block_1234 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 5036020926641 130459631616 390842023572=true := by
  decide +kernel

theorem record_block_1235 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 1678673642213 391378894848 1173599812539=true := by
  decide +kernel

theorem record_block_1236 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 559557880737 1174136684544 3521873179440=true := by
  decide +kernel

theorem record_block_1237 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 186519293579 3522410053632 10566693280143=true := by
  decide +kernel

theorem record_block_1238 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 62173097859 10567230160896 31701153582252=true := by
  decide +kernel

theorem record_block_1239 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 20724365953 31701690482688 95104534488579=true := by
  decide +kernel

theorem record_block_1240 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 6908121984 95105071448064 285314677207560=true := by
  decide +kernel

theorem record_block_1241 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 2302707328 285315214344192 855945105364503=true := by
  decide +kernel

theorem record_block_1242 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 767569109 855945643032576 2567836389835332=true := by
  decide +kernel

theorem record_block_1243 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 255856369 2567836929097728 7703510243247819=true := by
  decide +kernel

theorem record_block_1244 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 85285456 7703510787293184 23110531803485280=true := by
  decide +kernel

theorem record_block_1245 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 28428485 23110532361879552 69331596484197663=true := by
  decide +kernel

theorem record_block_1246 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 9476161 69331597085638656 207994790526334812=true := by
  decide +kernel

theorem record_block_1247 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 3158720 207994791256915968 623984372652746259=true := by
  decide +kernel

theorem record_block_1248 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 1052906 623984373770747904 1871953119031980600=true := by
  decide +kernel

theorem record_block_1249 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 350968 1871953121312243712 5615859358169683623=true := by
  decide +kernel
#check record_block_1249

theorem record_block_1250 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 116989 5615859363936731136 16847578075582792692=true := by
  decide +kernel

theorem record_block_1251 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 38996 16847578091810193408 50542734227822119899=true := by
  decide +kernel

theorem record_block_1252 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 23 12998 50542734275430580224 151628202684540101520=true := by
  decide +kernel

theorem record_block_1253 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 24 4332 151628202826291740672 454884608054694046383=true := by
  decide +kernel

theorem record_block_1254 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 25 1444 454884608478875222016 1364653824165155880972=true := by
  decide +kernel

theorem record_block_1255 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 26 481 1364653825436625666048 4093961472496541384739=true := by
  decide +kernel

theorem record_block_1256 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 27 160 4093961476309876998144 12281884417490697896040=true := by
  decide +kernel

theorem record_block_1257 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 28 53 12281884428929630994432 36845653252473167429943=true := by
  decide +kernel

theorem record_block_1258 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 29 17 36845653286788892983296 110536959757420576031652=true := by
  decide +kernel

theorem record_block_1259 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 29 1223753085173948 536870912 1073741823=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1230
  · exact record_block_1231
  · exact record_block_1232
  · exact record_block_1233
  · exact record_block_1234
  · exact record_block_1235
  · exact record_block_1236
  · exact record_block_1237
  · exact record_block_1238
  · exact record_block_1239
  · exact record_block_1240
  · exact record_block_1241
  · exact record_block_1242
  · exact record_block_1243
  · exact record_block_1244
  · exact record_block_1245
  · exact record_block_1246
  · exact record_block_1247
  · exact record_block_1248
  · exact record_block_1249
  · exact record_block_1250
  · exact record_block_1251
  · exact record_block_1252
  · exact record_block_1253
  · exact record_block_1254
  · exact record_block_1255
  · exact record_block_1256
  · exact record_block_1257
  · exact record_block_1258

theorem record_block_1260 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 203958847528991 3221225472 8589934588=true := by
  decide +kernel

theorem record_block_1261 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 67986282509663 9663676416 27917287411=true := by
  decide +kernel

theorem record_block_1262 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 22662094169887 28991029248 85899345880=true := by
  decide +kernel

theorem record_block_1263 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 7554031389962 86973087744 259845521287=true := by
  decide +kernel

theorem record_block_1264 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 2518010463320 260919263232 781684047508=true := by
  decide +kernel

theorem record_block_1265 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 839336821106 782757789696 2347199626171=true := by
  decide +kernel

theorem record_block_1266 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 279778940368 2348273369088 7043746362160=true := by
  decide +kernel

theorem record_block_1267 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 93259646789 7044820107264 21133386570127=true := by
  decide +kernel

theorem record_block_1268 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 31086548929 21134460321792 63402307194028=true := by
  decide +kernel

theorem record_block_1269 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 10362182976 63403380965376 190209069065731=true := by
  decide +kernel

theorem record_block_1270 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 3454060992 190210142896128 570629354680840=true := by
  decide +kernel

theorem record_block_1271 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 1151353664 570630428688384 1711890211526167=true := by
  decide +kernel

theorem record_block_1272 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 383784554 1711891286065152 5135672782062148=true := by
  decide +kernel

theorem record_block_1273 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 127928184 5135673858195456 15407020493670091=true := by
  decide +kernel

theorem record_block_1274 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 42642728 15407021574586368 46221063628493920=true := by
  decide +kernel

theorem record_block_1275 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 14214242 46221064723759104 138663193032965407=true := by
  decide +kernel

theorem record_block_1276 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 4738080 138663194171277312 415989581246379868=true := by
  decide +kernel

theorem record_block_1277 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 1579360 415989582513831936 1247968745886623251=true := by
  decide +kernel

theorem record_block_1278 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 526453 1247968747541495808 3743906239807353400=true := by
  decide +kernel

theorem record_block_1279 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 175484 3743906242624487424 11231718721569543847=true := by
  decide +kernel

theorem record_block_1280 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 58494 11231718727873462272 33695156166856115188=true := by
  decide +kernel

theorem record_block_1281 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 19498 33695156183620386816 101085468502715829211=true := by
  decide +kernel

theorem record_block_1282 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 23 6499 101085468550861160448 303256405510294971280=true := by
  decide +kernel

theorem record_block_1283 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 24 2166 303256405652583481344 909769216533032397487=true := by
  decide +kernel

theorem record_block_1284 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 25 722 909769216957750444032 2729307649601244676108=true := by
  decide +kernel

theorem record_block_1285 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 26 240 2729307650873251332096 8187922948805881511971=true := by
  decide +kernel

theorem record_block_1286 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 27 80 8187922952619753996288 24563768846419792019560=true := by
  decide +kernel

theorem record_block_1287 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 28 26 24563768857859261988864 73691306539261523542327=true := by
  decide +kernel

theorem record_block_1288 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 29 8 73691306573577785966592 221073919617786718110628=true := by
  decide +kernel

theorem record_block_1289 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 30 2 221073919720733357899776 663221758853362301815531=true := by
  decide +kernel

theorem record_block_1290 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 30 611876542586974 1073741824 2147483647=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1260
  · exact record_block_1261
  · exact record_block_1262
  · exact record_block_1263
  · exact record_block_1264
  · exact record_block_1265
  · exact record_block_1266
  · exact record_block_1267
  · exact record_block_1268
  · exact record_block_1269
  · exact record_block_1270
  · exact record_block_1271
  · exact record_block_1272
  · exact record_block_1273
  · exact record_block_1274
  · exact record_block_1275
  · exact record_block_1276
  · exact record_block_1277
  · exact record_block_1278
  · exact record_block_1279
  · exact record_block_1280
  · exact record_block_1281
  · exact record_block_1282
  · exact record_block_1283
  · exact record_block_1284
  · exact record_block_1285
  · exact record_block_1286
  · exact record_block_1287
  · exact record_block_1288
  · exact record_block_1289

theorem record_block_1291 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 101979423764495 6442450944 17179869180=true := by
  decide +kernel

theorem record_block_1292 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 33993141254831 19327352832 55834574835=true := by
  decide +kernel

theorem record_block_1293 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 11331047084943 57982058496 171798691800=true := by
  decide +kernel

theorem record_block_1294 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 3777015694981 173946175488 519691042695=true := by
  decide +kernel

theorem record_block_1295 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 1259005231660 521838526464 1563368095380=true := by
  decide +kernel

theorem record_block_1296 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 419668410553 1565515579392 4694399253435=true := by
  decide +kernel

theorem record_block_1297 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 139889470184 4696546738176 14087492727600=true := by
  decide +kernel

theorem record_block_1298 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 46629823394 14089640214528 42266773150095=true := by
  decide +kernel

theorem record_block_1299 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 15543274464 42268920643584 126804614417580=true := by
  decide +kernel
#check record_block_1299

theorem record_block_1300 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 5181091488 126806761930752 380418138220035=true := by
  decide +kernel

theorem record_block_1301 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 1727030496 380420285792256 1141258709627400=true := by
  decide +kernel

theorem record_block_1302 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 575676832 1141260857376768 3423780423849495=true := by
  decide +kernel

theorem record_block_1303 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 191892277 3423782572130304 10271345566515780=true := by
  decide +kernel

theorem record_block_1304 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 63964092 10271347716390912 30814040994514635=true := by
  decide +kernel

theorem record_block_1305 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 21321364 30814043149172736 92442127278511200=true := by
  decide +kernel

theorem record_block_1306 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 7107121 92442129447518208 277326386130500895=true := by
  decide +kernel

theorem record_block_1307 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 2369040 277326388342554624 831979162686469980=true := by
  decide +kernel

theorem record_block_1308 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 789680 831979165027663872 2495937492354377235=true := by
  decide +kernel

theorem record_block_1309 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 263226 2495937495082991616 7487812481358099000=true := by
  decide +kernel

theorem record_block_1310 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 87742 7487812485248974848 22463437448369264295=true := by
  decide +kernel

theorem record_block_1311 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 29247 22463437455746924544 67390312349402760180=true := by
  decide +kernel

theorem record_block_1312 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 9749 67390312367240773632 202170937052503247835=true := by
  decide +kernel

theorem record_block_1313 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 23 3249 202170937101722320896 606512811161804710800=true := by
  decide +kernel

theorem record_block_1314 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 24 1083 606512811305166962688 1819538433489709099695=true := by
  decide +kernel

theorem record_block_1315 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 25 361 1819538433915500888064 5458615300473422266380=true := by
  decide +kernel

theorem record_block_1316 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 26 120 5458615301746502664192 16375845901424561766435=true := by
  decide +kernel

theorem record_block_1317 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 27 40 16375845905239507992576 49127537704277980266600=true := by
  decide +kernel

theorem record_block_1318 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 28 13 49127537715718523977728 147382613112838235767095=true := by
  decide +kernel

theorem record_block_1319 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 29 4 147382613147155571933184 442147839338519002268580=true := by
  decide +kernel

theorem record_block_1320 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 30 1 442147839441466715799552 1326443518015561301773035=true := by
  decide +kernel

theorem record_block_1321 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 31 305938271293487 2147483648 4294967295=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1291
  · exact record_block_1292
  · exact record_block_1293
  · exact record_block_1294
  · exact record_block_1295
  · exact record_block_1296
  · exact record_block_1297
  · exact record_block_1298
  · exact record_block_1299
  · exact record_block_1300
  · exact record_block_1301
  · exact record_block_1302
  · exact record_block_1303
  · exact record_block_1304
  · exact record_block_1305
  · exact record_block_1306
  · exact record_block_1307
  · exact record_block_1308
  · exact record_block_1309
  · exact record_block_1310
  · exact record_block_1311
  · exact record_block_1312
  · exact record_block_1313
  · exact record_block_1314
  · exact record_block_1315
  · exact record_block_1316
  · exact record_block_1317
  · exact record_block_1318
  · exact record_block_1319
  · exact record_block_1320
  · rfl

theorem record_block_1322 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 50989711882247 12884901888 34359738364=true := by
  decide +kernel

theorem record_block_1323 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 16996570627415 38654705664 111669149683=true := by
  decide +kernel

theorem record_block_1324 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 5665523542471 115964116992 343597383640=true := by
  decide +kernel

theorem record_block_1325 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 1888507847490 347892350976 1039382085511=true := by
  decide +kernel

theorem record_block_1326 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 629502615830 1043677052928 3126736191124=true := by
  decide +kernel

theorem record_block_1327 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 209834205276 3131031158784 9388798507963=true := by
  decide +kernel

theorem record_block_1328 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 69944735092 9393093476352 28174985458480=true := by
  decide +kernel

theorem record_block_1329 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 23314911697 28179280429056 84533546310031=true := by
  decide +kernel

theorem record_block_1330 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 7771637232 84537841287168 253609228864684=true := by
  decide +kernel

theorem record_block_1331 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 2590545744 253613523861504 760836276528643=true := by
  decide +kernel

theorem record_block_1332 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 863515248 760840571584512 2282517419520520=true := by
  decide +kernel

theorem record_block_1333 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 287838416 2282521714753536 6847560848496151=true := by
  decide +kernel

theorem record_block_1334 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 95946138 6847565144260608 20542691135423044=true := by
  decide +kernel

theorem record_block_1335 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 31982046 20542695432781824 61628081996203723=true := by
  decide +kernel

theorem record_block_1336 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 10660682 61628086298345472 184884254578545760=true := by
  decide +kernel

theorem record_block_1337 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 3553560 184884258895036416 554652772325571871=true := by
  decide +kernel

theorem record_block_1338 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 1184520 554652776685109248 1663958325566650204=true := by
  decide +kernel

theorem record_block_1339 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 394840 1663958330055327744 4991874985289885203=true := by
  decide +kernel

theorem record_block_1340 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 131613 4991874990165983232 14975624964459590200=true := by
  decide +kernel

theorem record_block_1341 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 43871 14975624970497949696 44926874901968705191=true := by
  decide +kernel

theorem record_block_1342 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 14623 44926874911493849088 134780624714496050164=true := by
  decide +kernel

theorem record_block_1343 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 4874 134780624734481547264 404341874152078085083=true := by
  decide +kernel

theorem record_block_1344 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 23 1624 404341874203444641792 1213025622464824189840=true := by
  decide +kernel

theorem record_block_1345 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 24 541 1213025622610333925376 3639076867403062504111=true := by
  decide +kernel

theorem record_block_1346 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 25 180 3639076867831001776128 10917230602217777446924=true := by
  decide +kernel

theorem record_block_1347 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 26 60 10917230603493005328384 32751691806661922275363=true := by
  decide +kernel

theorem record_block_1348 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 27 20 32751691810479015985152 98255075419994356760680=true := by
  decide +kernel

theorem record_block_1349 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 28 6 98255075431437047955456 294765226259991660216631=true := by
  decide +kernel
#check record_block_1349

theorem record_block_1350 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 29 2 294765226294311143866368 884295678779983570584484=true := by
  decide +kernel

theorem record_block_1351 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 32 152969135646743 4294967296 8589934591=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1322
  · exact record_block_1323
  · exact record_block_1324
  · exact record_block_1325
  · exact record_block_1326
  · exact record_block_1327
  · exact record_block_1328
  · exact record_block_1329
  · exact record_block_1330
  · exact record_block_1331
  · exact record_block_1332
  · exact record_block_1333
  · exact record_block_1334
  · exact record_block_1335
  · exact record_block_1336
  · exact record_block_1337
  · exact record_block_1338
  · exact record_block_1339
  · exact record_block_1340
  · exact record_block_1341
  · exact record_block_1342
  · exact record_block_1343
  · exact record_block_1344
  · exact record_block_1345
  · exact record_block_1346
  · exact record_block_1347
  · exact record_block_1348
  · exact record_block_1349
  · exact record_block_1350
  · rfl
  · rfl
  · rfl

theorem record_block_1352 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 25494855941123 25769803776 68719476732=true := by
  decide +kernel

theorem record_block_1353 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 8498285313707 77309411328 223338299379=true := by
  decide +kernel

theorem record_block_1354 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 2832761771235 231928233984 687194767320=true := by
  decide +kernel

theorem record_block_1355 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 944253923745 695784701952 2078764171143=true := by
  decide +kernel

theorem record_block_1356 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 314751307915 2087354105856 6253472382612=true := by
  decide +kernel

theorem record_block_1357 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 104917102638 6262062317568 18777597017019=true := by
  decide +kernel

theorem record_block_1358 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 34972367546 18786186952704 56349970920240=true := by
  decide +kernel

theorem record_block_1359 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 11657455848 56358560858112 169067092629903=true := by
  decide +kernel

theorem record_block_1360 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 3885818616 169075682574336 507218457758892=true := by
  decide +kernel

theorem record_block_1361 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 1295272872 507227047723008 1521672553145859=true := by
  decide +kernel

theorem record_block_1362 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 431757624 1521681143169024 4565034839306760=true := by
  decide +kernel

theorem record_block_1363 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 143919208 4565043429507072 13695121697789463=true := by
  decide +kernel

theorem record_block_1364 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 47973069 13695130288521216 41085382273237572=true := by
  decide +kernel

theorem record_block_1365 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 15991023 41085390865563648 123256163999581899=true := by
  decide +kernel

theorem record_block_1366 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 5330341 123256172596690944 369768509178614880=true := by
  decide +kernel

theorem record_block_1367 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 1776780 369768517790072832 1109305544715713823=true := by
  decide +kernel

theorem record_block_1368 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 592260 1109305553370218496 3327916651327010652=true := by
  decide +kernel

theorem record_block_1369 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 197420 3327916660110655488 9983749971160901139=true := by
  decide +kernel

theorem record_block_1370 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 65806 9983749980331966464 29951249930662572600=true := by
  decide +kernel

theorem record_block_1371 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 21935 29951249940995899392 89853749809167586983=true := by
  decide +kernel

theorem record_block_1372 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 7311 89853749822987698176 269561249444682630132=true := by
  decide +kernel

theorem record_block_1373 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 2437 269561249468963094528 808683748351227759579=true := by
  decide +kernel

theorem record_block_1374 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 23 812 808683748406889283584 2426051245070863147920=true := by
  decide +kernel

theorem record_block_1375 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 24 270 2426051245220667850752 7278153735229769312943=true := by
  decide +kernel

theorem record_block_1376 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 25 90 7278153735662003552256 21834461205706487808012=true := by
  decide +kernel

theorem record_block_1377 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 26 30 21834461206986010656768 65503383617136643293219=true := by
  decide +kernel

theorem record_block_1378 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 27 10 65503383620958031970304 196510150851427109748840=true := by
  decide +kernel

theorem record_block_1379 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 28 3 196510150862874095910912 589530452554298509115703=true := by
  decide +kernel

theorem record_block_1380 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 29 1 589530452588622287732736 1768591357662912707216292=true := by
  decide +kernel

theorem record_block_1381 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 33 76484567823371 8589934592 17179869183=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1352
  · exact record_block_1353
  · exact record_block_1354
  · exact record_block_1355
  · exact record_block_1356
  · exact record_block_1357
  · exact record_block_1358
  · exact record_block_1359
  · exact record_block_1360
  · exact record_block_1361
  · exact record_block_1362
  · exact record_block_1363
  · exact record_block_1364
  · exact record_block_1365
  · exact record_block_1366
  · exact record_block_1367
  · exact record_block_1368
  · exact record_block_1369
  · exact record_block_1370
  · exact record_block_1371
  · exact record_block_1372
  · exact record_block_1373
  · exact record_block_1374
  · exact record_block_1375
  · exact record_block_1376
  · exact record_block_1377
  · exact record_block_1378
  · exact record_block_1379
  · exact record_block_1380
  · rfl
  · rfl
  · rfl
  · rfl

theorem record_block_1382 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 12747427970561 51539607552 137438953468=true := by
  decide +kernel

theorem record_block_1383 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 4249142656853 154618822656 446676598771=true := by
  decide +kernel

theorem record_block_1384 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 1416380885617 463856467968 1374389534680=true := by
  decide +kernel

theorem record_block_1385 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 472126961872 1391569403904 4157528342407=true := by
  decide +kernel

theorem record_block_1386 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 157375653957 4174708211712 12506944765588=true := by
  decide +kernel

theorem record_block_1387 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 52458551319 12524124635136 37555194035131=true := by
  decide +kernel

theorem record_block_1388 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 17486183773 37572373905408 112699941843760=true := by
  decide +kernel

theorem record_block_1389 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 5828727924 112717121716224 338134185269647=true := by
  decide +kernel

theorem record_block_1390 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 1942909308 338151365148672 1014436915547308=true := by
  decide +kernel

theorem record_block_1391 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 647636436 1014454095446016 3043345106380291=true := by
  decide +kernel

theorem record_block_1392 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 215878812 3043362286338048 9130069678879240=true := by
  decide +kernel

theorem record_block_1393 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 71959604 9130086859014144 27390243396376087=true := by
  decide +kernel

theorem record_block_1394 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 23986534 27390260577042432 82170764548866628=true := by
  decide +kernel

theorem record_block_1395 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 7995511 82170781731127296 246512328006338251=true := by
  decide +kernel

theorem record_block_1396 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 2665170 246512345193381888 739537018378753120=true := by
  decide +kernel

theorem record_block_1397 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 888390 739537035580145664 2218611089495997727=true := by
  decide +kernel

theorem record_block_1398 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 296130 2218611106740436992 6655833302847731548=true := by
  decide +kernel

theorem record_block_1399 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 98710 6655833320221310976 19967499942902933011=true := by
  decide +kernel
#check record_block_1399

theorem record_block_1400 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 32903 19967499960663932928 59902499863068537400=true := by
  decide +kernel

theorem record_block_1401 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 10967 59902499881991798784 179707499623565350567=true := by
  decide +kernel

theorem record_block_1402 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 3655 179707499645975396352 539122498905055790068=true := by
  decide +kernel

theorem record_block_1403 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 1218 539122498937926189056 1617367496749527108571=true := by
  decide +kernel

theorem record_block_1404 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 23 406 1617367496813778567168 4852102490282941064080=true := by
  decide +kernel

theorem record_block_1405 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 24 135 4852102490441335701504 14556307470883182930607=true := by
  decide +kernel

theorem record_block_1406 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 25 45 14556307471324007104512 43668922412683908530188=true := by
  decide +kernel

theorem record_block_1407 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 26 15 43668922413972021313536 131006767238086085328931=true := by
  decide +kernel

theorem record_block_1408 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 27 5 131006767241916063940608 393020301714292615725160=true := by
  decide +kernel

theorem record_block_1409 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 28 1 393020301725748191821824 1179060905142912206913847=true := by
  decide +kernel

theorem record_block_1410 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 34 38242283911685 17179869184 34359738367=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1382
  · exact record_block_1383
  · exact record_block_1384
  · exact record_block_1385
  · exact record_block_1386
  · exact record_block_1387
  · exact record_block_1388
  · exact record_block_1389
  · exact record_block_1390
  · exact record_block_1391
  · exact record_block_1392
  · exact record_block_1393
  · exact record_block_1394
  · exact record_block_1395
  · exact record_block_1396
  · exact record_block_1397
  · exact record_block_1398
  · exact record_block_1399
  · exact record_block_1400
  · exact record_block_1401
  · exact record_block_1402
  · exact record_block_1403
  · exact record_block_1404
  · exact record_block_1405
  · exact record_block_1406
  · exact record_block_1407
  · exact record_block_1408
  · exact record_block_1409
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem record_block_1411 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 6373713985280 103079215104 274877906940=true := by
  decide +kernel

theorem record_block_1412 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 2124571328426 309237645312 893353197555=true := by
  decide +kernel

theorem record_block_1413 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 708190442808 927712935936 2748779069400=true := by
  decide +kernel

theorem record_block_1414 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 236063480936 2783138807808 8315056684935=true := by
  decide +kernel

theorem record_block_1415 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 78687826978 8349416423424 25013889531540=true := by
  decide +kernel

theorem record_block_1416 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 26229275659 25048249270272 75110388071355=true := by
  decide +kernel

theorem record_block_1417 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 8743091886 75144747810816 225399883690800=true := by
  decide +kernel

theorem record_block_1418 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 2914363962 225434243432448 676268370549135=true := by
  decide +kernel

theorem record_block_1419 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 971454654 676302730297344 2028873831124140=true := by
  decide +kernel

theorem record_block_1420 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 323818218 2028908190892032 6086690212849155=true := by
  decide +kernel

theorem record_block_1421 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 107939406 6086724572676096 18260139358024200=true := by
  decide +kernel

theorem record_block_1422 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 35979802 18260173718028288 54780486793549335=true := by
  decide +kernel

theorem record_block_1423 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 11993267 54780521154084864 164341529100124740=true := by
  decide +kernel

theorem record_block_1424 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 3997755 164341563462254592 493024656019850955=true := by
  decide +kernel

theorem record_block_1425 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 1332585 493024690386763776 1479074036779029600=true := by
  decide +kernel

theorem record_block_1426 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 444195 1479074071160291328 4437222179056565535=true := by
  decide +kernel

theorem record_block_1427 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 148065 4437222213480873984 13311666605889173340=true := by
  decide +kernel

theorem record_block_1428 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 49355 13311666640442621952 39934999886386996755=true := by
  decide +kernel

theorem record_block_1429 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 16451 39934999921327865856 119804999727880467000=true := by
  decide +kernel

theorem record_block_1430 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 5483 119804999763983597568 359414999252360877735=true := by
  decide +kernel

theorem record_block_1431 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 1827 359414999291950792704 1078244997825802109940=true := by
  decide +kernel

theorem record_block_1432 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 609 1078244997875852378112 3234734993546125806555=true := by
  decide +kernel

theorem record_block_1433 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 23 203 3234734993627557134336 9704204980707096896400=true := by
  decide +kernel

theorem record_block_1434 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 24 67 9704204980882671403008 29112614942190010165935=true := by
  decide +kernel

theorem record_block_1435 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 25 22 29112614942648014209024 87337844826638749974540=true := by
  decide +kernel

theorem record_block_1436 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 26 7 87337844827944042627072 262013534479984969400355=true := by
  decide +kernel

theorem record_block_1437 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 27 2 262013534483832127881216 786040603440023627677800=true := by
  decide +kernel

theorem record_block_1438 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 35 19121141955842 34359738368 68719476735=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1411
  · exact record_block_1412
  · exact record_block_1413
  · exact record_block_1414
  · exact record_block_1415
  · exact record_block_1416
  · exact record_block_1417
  · exact record_block_1418
  · exact record_block_1419
  · exact record_block_1420
  · exact record_block_1421
  · exact record_block_1422
  · exact record_block_1423
  · exact record_block_1424
  · exact record_block_1425
  · exact record_block_1426
  · exact record_block_1427
  · exact record_block_1428
  · exact record_block_1429
  · exact record_block_1430
  · exact record_block_1431
  · exact record_block_1432
  · exact record_block_1433
  · exact record_block_1434
  · exact record_block_1435
  · exact record_block_1436
  · exact record_block_1437
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem record_block_1439 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 3186856992640 206158430208 549755813884=true := by
  decide +kernel

theorem record_block_1440 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 1062285664213 618475290624 1786706395123=true := by
  decide +kernel

theorem record_block_1441 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 354095221404 1855425871872 5497558138840=true := by
  decide +kernel

theorem record_block_1442 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 118031740468 5566277615616 16630113369991=true := by
  decide +kernel

theorem record_block_1443 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 39343913489 16698832846848 50027779063444=true := by
  decide +kernel

theorem record_block_1444 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 13114637829 50096498540544 150220776143803=true := by
  decide +kernel

theorem record_block_1445 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 4371545943 150289495621632 450799767384880=true := by
  decide +kernel

theorem record_block_1446 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 1457181981 450868486864896 1352536741108111=true := by
  decide +kernel

theorem record_block_1447 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 485727327 1352605460594688 4057747662277804=true := by
  decide +kernel

theorem record_block_1448 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 161909109 4057816381784064 12173380425786883=true := by
  decide +kernel

theorem record_block_1449 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 53969703 12173449145352192 36520278716314120=true := by
  decide +kernel
#check record_block_1449

theorem record_block_1450 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 17989901 36520347436056576 109560973587895831=true := by
  decide +kernel

theorem record_block_1451 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 5996633 109561042308169728 328683058202640964=true := by
  decide +kernel

theorem record_block_1452 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 1998877 328683126924509184 986049312046876363=true := by
  decide +kernel

theorem record_block_1453 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 666292 986049380773527552 2958148073579582560=true := by
  decide +kernel

theorem record_block_1454 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 222097 2958148142320582656 8874444358177701151=true := by
  decide +kernel

theorem record_block_1455 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 74032 8874444426961747968 26623333211972056924=true := by
  decide +kernel

theorem record_block_1456 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 24677 26623333280885243904 79869999773355124243=true := by
  decide +kernel

theorem record_block_1457 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 8225 79869999842655731712 239609999457504326200=true := by
  decide +kernel

theorem record_block_1458 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 2741 239609999527967195136 718829998509951932071=true := by
  decide +kernel

theorem record_block_1459 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 913 718829998583901585408 2156489995667294749684=true := by
  decide +kernel

theorem record_block_1460 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 304 2156489995751704756224 6469469987139323202523=true := by
  decide +kernel

theorem record_block_1461 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 23 101 6469469987255114268672 19408409961555408561040=true := by
  decide +kernel

theorem record_block_1462 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 24 33 19408409961765342806016 58225229884803664636591=true := by
  decide +kernel

theorem record_block_1463 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 25 11 58225229885296028418048 174675689654548432863244=true := by
  decide +kernel

theorem record_block_1464 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 26 3 174675689655888085254144 524027068963782737543203=true := by
  decide +kernel

theorem record_block_1465 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 27 1 524027068967664255762432 1572081206891485651583080=true := by
  decide +kernel

theorem record_block_1466 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 36 9560570977921 68719476736 137438953471=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1439
  · exact record_block_1440
  · exact record_block_1441
  · exact record_block_1442
  · exact record_block_1443
  · exact record_block_1444
  · exact record_block_1445
  · exact record_block_1446
  · exact record_block_1447
  · exact record_block_1448
  · exact record_block_1449
  · exact record_block_1450
  · exact record_block_1451
  · exact record_block_1452
  · exact record_block_1453
  · exact record_block_1454
  · exact record_block_1455
  · exact record_block_1456
  · exact record_block_1457
  · exact record_block_1458
  · exact record_block_1459
  · exact record_block_1460
  · exact record_block_1461
  · exact record_block_1462
  · exact record_block_1463
  · exact record_block_1464
  · exact record_block_1465
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem record_block_1467 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 1593428496320 412316860416 1099511627772=true := by
  decide +kernel

theorem record_block_1468 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 531142832106 1236950581248 3573412790259=true := by
  decide +kernel

theorem record_block_1469 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 177047610702 3710851743744 10995116277720=true := by
  decide +kernel

theorem record_block_1470 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 59015870234 11132555231232 33260226740103=true := by
  decide +kernel

theorem record_block_1471 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 19671956744 33397665693696 100055558127252=true := by
  decide +kernel

theorem record_block_1472 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 6557318914 100192997081088 300441552288699=true := by
  decide +kernel

theorem record_block_1473 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 2185772971 300578991243264 901599534773040=true := by
  decide +kernel

theorem record_block_1474 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 728590990 901736973729792 2705073482226063=true := by
  decide +kernel

theorem record_block_1475 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 242863663 2705210921189376 8115495324585132=true := by
  decide +kernel

theorem record_block_1476 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 80954554 8115632763568128 24346760851662339=true := by
  decide +kernel

theorem record_block_1477 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 26984851 24346898290704384 73040557432893960=true := by
  decide +kernel

theorem record_block_1478 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 8994950 73040694872113152 219121947176588823=true := by
  decide +kernel

theorem record_block_1479 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 2998316 219122084616339456 657366116407673412=true := by
  decide +kernel

theorem record_block_1480 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 999438 657366253849018368 1972098624100927179=true := by
  decide +kernel

theorem record_block_1481 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 333146 1972098761547055104 5916296147180688480=true := by
  decide +kernel

theorem record_block_1482 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 111048 5916296284641165312 17748888716419972383=true := by
  decide +kernel

theorem record_block_1483 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 37016 17748888853923495936 53246666424137824092=true := by
  decide +kernel

theorem record_block_1484 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 12338 53246666561770487808 159739999547291379219=true := by
  decide +kernel

theorem record_block_1485 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 4112 159739999685311463424 479219998916752044600=true := by
  decide +kernel

theorem record_block_1486 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 1370 479219999055934390272 1437659997025134040743=true := by
  decide +kernel

theorem record_block_1487 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 456 1437659997167803170816 4312979991350280029172=true := by
  decide +kernel

theorem record_block_1488 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 152 4312979991503409512448 12938939974325717994459=true := by
  decide +kernel

theorem record_block_1489 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 23 50 12938939974510228537344 38816819923252031890320=true := by
  decide +kernel

theorem record_block_1490 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 24 16 38816819923530685612032 116450459770030973577903=true := by
  decide +kernel

theorem record_block_1491 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 25 5 116450459770592056836096 349351379310367798640652=true := by
  decide +kernel

theorem record_block_1492 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 26 1 349351379311776170508288 1048054137931378273828899=true := by
  decide +kernel

theorem record_block_1493 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 37 4780285488960 137438953472 274877906943=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1467
  · exact record_block_1468
  · exact record_block_1469
  · exact record_block_1470
  · exact record_block_1471
  · exact record_block_1472
  · exact record_block_1473
  · exact record_block_1474
  · exact record_block_1475
  · exact record_block_1476
  · exact record_block_1477
  · exact record_block_1478
  · exact record_block_1479
  · exact record_block_1480
  · exact record_block_1481
  · exact record_block_1482
  · exact record_block_1483
  · exact record_block_1484
  · exact record_block_1485
  · exact record_block_1486
  · exact record_block_1487
  · exact record_block_1488
  · exact record_block_1489
  · exact record_block_1490
  · exact record_block_1491
  · exact record_block_1492
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem record_block_1494 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 796714248160 824633720832 2199023255548=true := by
  decide +kernel

theorem record_block_1495 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 265571416053 2473901162496 7146825580531=true := by
  decide +kernel

theorem record_block_1496 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 88523805351 7421703487488 21990232555480=true := by
  decide +kernel

theorem record_block_1497 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 29507935117 22265110462464 66520453480327=true := by
  decide +kernel

theorem record_block_1498 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 9835978372 66795331387392 200111116254868=true := by
  decide +kernel

theorem record_block_1499 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 3278659457 200385994162176 600883104578491=true := by
  decide +kernel
#check record_block_1499

theorem record_block_1500 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 1092886485 601157982486528 1803199069549360=true := by
  decide +kernel

theorem record_block_1501 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 364295495 1803473947459584 5410146964461967=true := by
  decide +kernel

theorem record_block_1502 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 121431831 5410421842378752 16230990649199788=true := by
  decide +kernel

theorem record_block_1503 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 40477277 16231265527136256 48693521703413251=true := by
  decide +kernel

theorem record_block_1504 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 13492425 48693796581408768 146081114866053640=true := by
  decide +kernel

theorem record_block_1505 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 4497475 146081389744226304 438243894353974807=true := by
  decide +kernel

theorem record_block_1506 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 1499158 438244169232678912 1314732232817738308=true := by
  decide +kernel

theorem record_block_1507 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 499719 1314732507698036736 3944197248209028811=true := by
  decide +kernel

theorem record_block_1508 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 166573 3944197523094110208 11832592294382900320=true := by
  decide +kernel

theorem record_block_1509 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 55524 11832592569282330624 35497777432904514847=true := by
  decide +kernel

theorem record_block_1510 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 18508 35497777707846991872 106493332848469358428=true := by
  decide +kernel

theorem record_block_1511 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 6169 106493333123540975616 319479999095163889171=true := by
  decide +kernel

theorem record_block_1512 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 2056 319479999370622926848 958439997835247481400=true := by
  decide +kernel

theorem record_block_1513 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 685 958439998111868780544 2875319994055498258087=true := by
  decide +kernel

theorem record_block_1514 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 228 2875319994335606341632 8625959982716250588148=true := by
  decide +kernel

theorem record_block_1515 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 76 8625959983006819024896 25877879948698507578331=true := by
  decide +kernel

theorem record_block_1516 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 23 25 25877879949020457074688 77633639846645278548880=true := by
  decide +kernel

theorem record_block_1517 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 24 8 77633639847061371224064 232900919540485591460527=true := by
  decide +kernel

theorem record_block_1518 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 25 2 232900919541184113672192 698702758622006530195468=true := by
  decide +kernel

theorem record_block_1519 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 38 2390142744480 274877906944 549755813887=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1494
  · exact record_block_1495
  · exact record_block_1496
  · exact record_block_1497
  · exact record_block_1498
  · exact record_block_1499
  · exact record_block_1500
  · exact record_block_1501
  · exact record_block_1502
  · exact record_block_1503
  · exact record_block_1504
  · exact record_block_1505
  · exact record_block_1506
  · exact record_block_1507
  · exact record_block_1508
  · exact record_block_1509
  · exact record_block_1510
  · exact record_block_1511
  · exact record_block_1512
  · exact record_block_1513
  · exact record_block_1514
  · exact record_block_1515
  · exact record_block_1516
  · exact record_block_1517
  · exact record_block_1518
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem record_block_1520 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 398357124080 1649267441664 4398046511100=true := by
  decide +kernel

theorem record_block_1521 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 132785708026 4947802324992 14293651161075=true := by
  decide +kernel

theorem record_block_1522 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 44261902675 14843406974976 43980465111000=true := by
  decide +kernel

theorem record_block_1523 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 14753967558 44530220924928 133040906960775=true := by
  decide +kernel

theorem record_block_1524 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 4917989186 133590662774784 400222232510100=true := by
  decide +kernel

theorem record_block_1525 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 1639329728 400771988324352 1201766209158075=true := by
  decide +kernel

theorem record_block_1526 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 546443242 1202315964973056 3606398139102000=true := by
  decide +kernel

theorem record_block_1527 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 182147747 3606947894919168 10820293928933775=true := by
  decide +kernel

theorem record_block_1528 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 60715915 10820843684757504 32461981298429100=true := by
  decide +kernel

theorem record_block_1529 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 20238638 32462531054272512 97387043406915075=true := by
  decide +kernel

theorem record_block_1530 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 6746212 97387593162817536 292162229732373000=true := by
  decide +kernel

theorem record_block_1531 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 2248737 292162779488452608 876487788708746775=true := by
  decide +kernel

theorem record_block_1532 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 749579 876488338465357824 2629464465637868100=true := by
  decide +kernel

theorem record_block_1533 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 249859 2629465015396073472 7888394496425232075=true := by
  decide +kernel

theorem record_block_1534 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 83286 7888395046188220416 23665184588787324000=true := by
  decide +kernel

theorem record_block_1535 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 27762 23665185138564661248 70995554865873599775=true := by
  decide +kernel

theorem record_block_1536 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 9254 70995555415693983744 212986665697132427100=true := by
  decide +kernel

theorem record_block_1537 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 3084 212986666247081951232 638959998190908909075=true := by
  decide +kernel

theorem record_block_1538 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 1028 638959998741245853696 1916879995672238355000=true := by
  decide +kernel

theorem record_block_1539 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 342 1916879996223737561088 5750639988116226692775=true := by
  decide +kernel

theorem record_block_1540 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 114 5750639988671212683264 17251919965448191706100=true := by
  decide +kernel

theorem record_block_1541 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 38 17251919966013638049792 51755759897444086746075=true := by
  decide +kernel

theorem record_block_1542 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 23 12 51755759898040914149376 155267279693431771866000=true := by
  decide +kernel

theorem record_block_1543 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 24 4 155267279694122742448128 465801839081394827225775=true := by
  decide +kernel

theorem record_block_1544 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 25 1 465801839082368227344384 1397405517245283993305100=true := by
  decide +kernel

theorem record_block_1545 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 39 1195071372240 549755813888 1099511627775=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1520
  · exact record_block_1521
  · exact record_block_1522
  · exact record_block_1523
  · exact record_block_1524
  · exact record_block_1525
  · exact record_block_1526
  · exact record_block_1527
  · exact record_block_1528
  · exact record_block_1529
  · exact record_block_1530
  · exact record_block_1531
  · exact record_block_1532
  · exact record_block_1533
  · exact record_block_1534
  · exact record_block_1535
  · exact record_block_1536
  · exact record_block_1537
  · exact record_block_1538
  · exact record_block_1539
  · exact record_block_1540
  · exact record_block_1541
  · exact record_block_1542
  · exact record_block_1543
  · exact record_block_1544
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem record_block_1546 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 199178562040 3298534883328 8796093022204=true := by
  decide +kernel

theorem record_block_1547 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 66392854013 9895604649984 28587302322163=true := by
  decide +kernel

theorem record_block_1548 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 22130951337 29686813949952 87960930222040=true := by
  decide +kernel

theorem record_block_1549 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 7376983779 89060441849856 266081813921671=true := by
  decide +kernel
#check record_block_1549

theorem record_block_1550 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 2458994593 267181325549568 800444465020564=true := by
  decide +kernel

theorem record_block_1551 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 819664864 801543976648704 2403532418317243=true := by
  decide +kernel

theorem record_block_1552 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 273221621 2404631929946112 7212796278207280=true := by
  decide +kernel

theorem record_block_1553 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 91073873 7213895789838336 21640587857877391=true := by
  decide +kernel

theorem record_block_1554 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 30357957 21641687369515008 64923962596887724=true := by
  decide +kernel

theorem record_block_1555 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 10119319 64925062108545024 194774086813918723=true := by
  decide +kernel

theorem record_block_1556 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 3373106 194775186325635072 584324459465011720=true := by
  decide +kernel

theorem record_block_1557 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 1124368 584325558976905216 1752975577418290711=true := by
  decide +kernel

theorem record_block_1558 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 374789 1752976676930715648 5258928931278127684=true := by
  decide +kernel

theorem record_block_1559 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 124929 5258930030792146944 15776788992857638603=true := by
  decide +kernel

theorem record_block_1560 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 41643 15776790092376440832 47330369177596171360=true := by
  decide +kernel

theorem record_block_1561 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 13881 47330370277129322496 141991109731811769631=true := by
  decide +kernel

theorem record_block_1562 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 4627 141991110831387967488 425973331394458564444=true := by
  decide +kernel

theorem record_block_1563 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 1542 425973332494163902464 1277919996382398948883=true := by
  decide +kernel

theorem record_block_1564 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 514 1277919997482491707392 3833759991346220102200=true := by
  decide +kernel

theorem record_block_1565 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 171 3833759992447475122176 11501279976237683562151=true := by
  decide +kernel

theorem record_block_1566 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 57 11501279977342425366528 34503839930912073942004=true := by
  decide +kernel

theorem record_block_1567 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 19 34503839932027276099584 103511519794935245081563=true := by
  decide +kernel

theorem record_block_1568 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 23 6 103511519796081828298752 310534559387004758500240=true := by
  decide +kernel

theorem record_block_1569 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 24 2 310534559388245484896256 931603678163213298756271=true := by
  decide +kernel

theorem record_block_1570 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 40 597535686120 1099511627776 2199023255551=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1546
  · exact record_block_1547
  · exact record_block_1548
  · exact record_block_1549
  · exact record_block_1550
  · exact record_block_1551
  · exact record_block_1552
  · exact record_block_1553
  · exact record_block_1554
  · exact record_block_1555
  · exact record_block_1556
  · exact record_block_1557
  · exact record_block_1558
  · exact record_block_1559
  · exact record_block_1560
  · exact record_block_1561
  · exact record_block_1562
  · exact record_block_1563
  · exact record_block_1564
  · exact record_block_1565
  · exact record_block_1566
  · exact record_block_1567
  · exact record_block_1568
  · exact record_block_1569
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem record_block_1571 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 99589281020 6597069766656 17592186044412=true := by
  decide +kernel

theorem record_block_1572 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 33196427006 19791209299968 57174604644339=true := by
  decide +kernel

theorem record_block_1573 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 11065475668 59373627899904 175921860444120=true := by
  decide +kernel

theorem record_block_1574 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 3688491889 178120883699712 532163627843463=true := by
  decide +kernel

theorem record_block_1575 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 1229497296 534362651099136 1600888930041492=true := by
  decide +kernel

theorem record_block_1576 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 409832432 1603087953297408 4807064836635579=true := by
  decide +kernel

theorem record_block_1577 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 136610810 4809263859892224 14425592556417840=true := by
  decide +kernel

theorem record_block_1578 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 45536936 14427791579676672 43281175715764623=true := by
  decide +kernel

theorem record_block_1579 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 15178978 43283374739030016 129847925193804972=true := by
  decide +kernel

theorem record_block_1580 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 5059659 129850124217090048 389548173627926019=true := by
  decide +kernel

theorem record_block_1581 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 1686553 389550372651270144 1168648918930289160=true := by
  decide +kernel

theorem record_block_1582 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 562184 1168651117953810432 3505951154837378583=true := by
  decide +kernel

theorem record_block_1583 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 187394 3505953353861431296 10517857862558646852=true := by
  decide +kernel

theorem record_block_1584 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 62464 10517860061584293888 31553577985722451659=true := by
  decide +kernel

theorem record_block_1585 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 20821 31553580184752881664 94660738355213866080=true := by
  decide +kernel

theorem record_block_1586 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 6940 94660740554258644992 283982219463688109343=true := by
  decide +kernel

theorem record_block_1587 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 2313 283982221662775934976 851946662789110839132=true := by
  decide +kernel

theorem record_block_1588 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 771 851946664988327804928 2555839992765379028499=true := by
  decide +kernel

theorem record_block_1589 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 257 2555839994964983414784 7667519982694183596600=true := by
  decide +kernel

theorem record_block_1590 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 85 7667519984894950244352 23002559952480597300903=true := by
  decide +kernel

theorem record_block_1591 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 28 23002559954684850733056 69007679861839838413812=true := by
  decide +kernel

theorem record_block_1592 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 9 69007679864054552199168 207023039589917561752539=true := by
  decide +kernel

theorem record_block_1593 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 23 3 207023039592163656597504 621069118774150731768720=true := by
  decide +kernel

theorem record_block_1594 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 24 1 621069118776490969792512 1863207356326850241817263=true := by
  decide +kernel

theorem record_block_1595 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 41 298767843060 2199023255552 4398046511103=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1571
  · exact record_block_1572
  · exact record_block_1573
  · exact record_block_1574
  · exact record_block_1575
  · exact record_block_1576
  · exact record_block_1577
  · exact record_block_1578
  · exact record_block_1579
  · exact record_block_1580
  · exact record_block_1581
  · exact record_block_1582
  · exact record_block_1583
  · exact record_block_1584
  · exact record_block_1585
  · exact record_block_1586
  · exact record_block_1587
  · exact record_block_1588
  · exact record_block_1589
  · exact record_block_1590
  · exact record_block_1591
  · exact record_block_1592
  · exact record_block_1593
  · exact record_block_1594
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem record_block_1596 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 49794640510 13194139533312 35184372088828=true := by
  decide +kernel

theorem record_block_1597 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 16598213503 39582418599936 114349209288691=true := by
  decide +kernel

theorem record_block_1598 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 5532737834 118747255799808 351843720888280=true := by
  decide +kernel

theorem record_block_1599 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 1844245944 356241767399424 1064327255687047=true := by
  decide +kernel
#check record_block_1599

theorem record_block_1600 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 614748648 1068725302198272 3201777860083348=true := by
  decide +kernel

theorem record_block_1601 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 204916216 3206175906594816 9614129673272251=true := by
  decide +kernel

theorem record_block_1602 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 68305405 9618527719784448 28851185112838960=true := by
  decide +kernel

theorem record_block_1603 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 22768468 28855583159353344 86562351431539087=true := by
  decide +kernel

theorem record_block_1604 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 7589489 86566749478060032 259695850387639468=true := by
  decide +kernel

theorem record_block_1605 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 2529829 259700248434180096 779096347255940611=true := by
  decide +kernel

theorem record_block_1606 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 843276 779100745302540288 2337297837860844040=true := by
  decide +kernel

theorem record_block_1607 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 281092 2337302235907620864 7011902309675554327=true := by
  decide +kernel

theorem record_block_1608 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 93697 7011906707722862592 21035715725119685188=true := by
  decide +kernel

theorem record_block_1609 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 31232 21035720123168587776 63107155971452077771=true := by
  decide +kernel

theorem record_block_1610 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 10410 63107160369505763328 189321476710449255520=true := by
  decide +kernel

theorem record_block_1611 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 3470 189321481108517289984 567964438927440788767=true := by
  decide +kernel

theorem record_block_1612 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 1156 567964443325551869952 1703893325578415388508=true := by
  decide +kernel

theorem record_block_1613 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 385 1703893329976655609856 5111679985531339187731=true := by
  decide +kernel

theorem record_block_1614 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 128 5111679989929966829568 15335039965390110585400=true := by
  decide +kernel

theorem record_block_1615 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 42 15335039969789900488704 46005119904966424778407=true := by
  decide +kernel

theorem record_block_1616 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 14 46005119909369701466112 138015359723695367357428=true := by
  decide +kernel

theorem record_block_1617 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 4 138015359728109104398336 414046079179882195094491=true := by
  decide +kernel

theorem record_block_1618 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 23 1 414046079184327313195008 1242138237548442678305680=true := by
  decide +kernel

theorem record_block_1619 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 42 149383921530 4398046511104 8796093022207=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1596
  · exact record_block_1597
  · exact record_block_1598
  · exact record_block_1599
  · exact record_block_1600
  · exact record_block_1601
  · exact record_block_1602
  · exact record_block_1603
  · exact record_block_1604
  · exact record_block_1605
  · exact record_block_1606
  · exact record_block_1607
  · exact record_block_1608
  · exact record_block_1609
  · exact record_block_1610
  · exact record_block_1611
  · exact record_block_1612
  · exact record_block_1613
  · exact record_block_1614
  · exact record_block_1615
  · exact record_block_1616
  · exact record_block_1617
  · exact record_block_1618
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem record_block_1620 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 24897320255 26388279066624 70368744177660=true := by
  decide +kernel

theorem record_block_1621 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 8299106751 79164837199872 228698418577395=true := by
  decide +kernel

theorem record_block_1622 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 2766368917 237494511599616 703687441776600=true := by
  decide +kernel

theorem record_block_1623 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 922122972 712483534798848 2128654511374215=true := by
  decide +kernel

theorem record_block_1624 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 307374324 2137450604396544 6403555720167060=true := by
  decide +kernel

theorem record_block_1625 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 102458108 6412351813189632 19228259346545595=true := by
  decide +kernel

theorem record_block_1626 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 34152702 19237055439568896 57702370225681200=true := by
  decide +kernel

theorem record_block_1627 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 11384234 57711166318706688 173124702863088015=true := by
  decide +kernel

theorem record_block_1628 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 3794744 173133498956120064 519391700775308460=true := by
  decide +kernel

theorem record_block_1629 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 1264914 519400496868360192 1558192694511969795=true := by
  decide +kernel

theorem record_block_1630 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 421638 1558201490605080576 4674595675721953800=true := by
  decide +kernel

theorem record_block_1631 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 140546 4674604471815241728 14023804619351905815=true := by
  decide +kernel

theorem record_block_1632 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 46848 14023813415445725184 42071431450241761860=true := by
  decide +kernel

theorem record_block_1633 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 15616 42071440246337175552 126214311942911329995=true := by
  decide +kernel

theorem record_block_1634 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 5205 126214320739011526656 378642953420920034400=true := by
  decide +kernel

theorem record_block_1635 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 1735 378642962217034579968 1135928877854946147615=true := by
  decide +kernel

theorem record_block_1636 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 578 1135928886651103739904 3407786651157024487260=true := by
  decide +kernel

theorem record_block_1637 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 192 3407786659953311219712 10223359971063259506195=true := by
  decide +kernel

theorem record_block_1638 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 64 10223359979859933659136 30670079930781964563000=true := by
  decide +kernel

theorem record_block_1639 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 21 30670079939579800977408 92010239809938079733415=true := by
  decide +kernel

theorem record_block_1640 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 7 92010239818739402932224 276030719447406425244660=true := by
  decide +kernel

theorem record_block_1641 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 2 276030719456218208796672 828092158359811461778395=true := by
  decide +kernel

theorem record_block_1642 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 43 74691960765 8796093022208 17592186044415=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1620
  · exact record_block_1621
  · exact record_block_1622
  · exact record_block_1623
  · exact record_block_1624
  · exact record_block_1625
  · exact record_block_1626
  · exact record_block_1627
  · exact record_block_1628
  · exact record_block_1629
  · exact record_block_1630
  · exact record_block_1631
  · exact record_block_1632
  · exact record_block_1633
  · exact record_block_1634
  · exact record_block_1635
  · exact record_block_1636
  · exact record_block_1637
  · exact record_block_1638
  · exact record_block_1639
  · exact record_block_1640
  · exact record_block_1641
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem record_block_1643 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 12448660127 52776558133248 140737488355324=true := by
  decide +kernel

theorem record_block_1644 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 4149553375 158329674399744 457396837154803=true := by
  decide +kernel

theorem record_block_1645 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 1383184458 474989023199232 1407374883553240=true := by
  decide +kernel

theorem record_block_1646 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 461061486 1424967069597696 4257309022748551=true := by
  decide +kernel

theorem record_block_1647 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 153687162 4274901208793088 12807111440334484=true := by
  decide +kernel

theorem record_block_1648 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 51229054 12824703626379264 38456518693092283=true := by
  decide +kernel

theorem record_block_1649 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 17076351 38474110879137792 115404740451365680=true := by
  decide +kernel
#check record_block_1649

theorem record_block_1650 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 5692117 115422332637413376 346249405726185871=true := by
  decide +kernel

theorem record_block_1651 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 1897372 346266997912240128 1038783401550646444=true := by
  decide +kernel

theorem record_block_1652 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 632457 1038800993736720384 3116385389024028163=true := by
  decide +kernel

theorem record_block_1653 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 210819 3116402981210161152 9349191351444173320=true := by
  decide +kernel

theorem record_block_1654 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 70273 9349208943630483456 28047609238704608791=true := by
  decide +kernel

theorem record_block_1655 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 23424 28047626830891450368 84142862900485915204=true := by
  decide +kernel

theorem record_block_1656 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 7808 84142880492674351104 252428623885829834443=true := by
  decide +kernel

theorem record_block_1657 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 2602 252428641478023053312 757285906841861592160=true := by
  decide +kernel

theorem record_block_1658 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 867 757285924434069159936 2271857755709956865311=true := by
  decide +kernel

theorem record_block_1659 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 289 2271857773302207479808 6815573302314242684764=true := by
  decide +kernel

theorem record_block_1660 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 96 6815573319906622439424 20446719942127100143123=true := by
  decide +kernel

theorem record_block_1661 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 32 20446719959719867318272 61340159861565672518200=true := by
  decide +kernel

theorem record_block_1662 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 10 61340159879159601954816 184020479619881389643431=true := by
  decide +kernel

theorem record_block_1663 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 3 184020479637478805864448 552061438894828541019124=true := by
  decide +kernel

theorem record_block_1664 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 22 1 552061438912436417593344 1656184316719669995146203=true := by
  decide +kernel

theorem record_block_1665 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 44 37345980382 17592186044416 35184372088831=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1643
  · exact record_block_1644
  · exact record_block_1645
  · exact record_block_1646
  · exact record_block_1647
  · exact record_block_1648
  · exact record_block_1649
  · exact record_block_1650
  · exact record_block_1651
  · exact record_block_1652
  · exact record_block_1653
  · exact record_block_1654
  · exact record_block_1655
  · exact record_block_1656
  · exact record_block_1657
  · exact record_block_1658
  · exact record_block_1659
  · exact record_block_1660
  · exact record_block_1661
  · exact record_block_1662
  · exact record_block_1663
  · exact record_block_1664
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem record_block_1666 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 6224330063 105553116266496 281474976710652=true := by
  decide +kernel

theorem record_block_1667 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 2074776687 316659348799488 914793674309619=true := by
  decide +kernel

theorem record_block_1668 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 691592229 949978046398464 2814749767106520=true := by
  decide +kernel

theorem record_block_1669 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 230530743 2849934139195392 8514618045497223=true := by
  decide +kernel

theorem record_block_1670 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 76843581 8549802417586176 25614222880669332=true := by
  decide +kernel

theorem record_block_1671 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 25614527 25649407252758528 76913037386185659=true := by
  decide +kernel

theorem record_block_1672 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 8538175 76948221758275584 230809480902734640=true := by
  decide +kernel

theorem record_block_1673 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 2846058 230844665274826752 692498811452381583=true := by
  decide +kernel

theorem record_block_1674 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 948686 692533995824480256 2077566803101322412=true := by
  decide +kernel

theorem record_block_1675 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 316228 2077601987473440768 6232770778048144899=true := by
  decide +kernel

theorem record_block_1676 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 105409 6232805962420322304 18698382702888612360=true := by
  decide +kernel

theorem record_block_1677 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 35136 18698417887260966912 56095218477410014743=true := by
  decide +kernel

theorem record_block_1678 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 11712 56095253661782900736 168285725800974221892=true := by
  decide +kernel

theorem record_block_1679 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 3904 168285760985348702208 504857247771666843339=true := by
  decide +kernel

theorem record_block_1680 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 1301 504857282956046106624 1514571813683744707680=true := by
  decide +kernel

theorem record_block_1681 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 433 1514571848868138319872 4543715511419978300703=true := by
  decide +kernel

theorem record_block_1682 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 144 4543715546604414959616 13631146604628679079772=true := by
  decide +kernel

theorem record_block_1683 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 48 13631146639813244878848 40893439884254781416979=true := by
  decide +kernel

theorem record_block_1684 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 16 40893439919439734636544 122680319723133088428600=true := by
  decide +kernel

theorem record_block_1685 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 5 122680319758319203909632 368040959239768009463463=true := by
  decide +kernel

theorem record_block_1686 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 21 1 368040959274957611728896 1104122877789672772568052=true := by
  decide +kernel

theorem record_block_1687 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 45 18672990191 35184372088832 70368744177663=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1666
  · exact record_block_1667
  · exact record_block_1668
  · exact record_block_1669
  · exact record_block_1670
  · exact record_block_1671
  · exact record_block_1672
  · exact record_block_1673
  · exact record_block_1674
  · exact record_block_1675
  · exact record_block_1676
  · exact record_block_1677
  · exact record_block_1678
  · exact record_block_1679
  · exact record_block_1680
  · exact record_block_1681
  · exact record_block_1682
  · exact record_block_1683
  · exact record_block_1684
  · exact record_block_1685
  · exact record_block_1686
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem record_block_1688 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 1 3112165031 211106232532992 562949953421308=true := by
  decide +kernel

theorem record_block_1689 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 2 1037388343 633318697598976 1829587348619251=true := by
  decide +kernel

theorem record_block_1690 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 3 345796114 1899956092796928 5629499534213080=true := by
  decide +kernel

theorem record_block_1691 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 4 115265371 5699868278390784 17029236090994567=true := by
  decide +kernel

theorem record_block_1692 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 5 38421790 17099604835172352 51228445761339028=true := by
  decide +kernel

theorem record_block_1693 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 6 12807263 51298814505517056 153826074772372411=true := by
  decide +kernel

theorem record_block_1694 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 7 4269087 153896443516551168 461618961805472560=true := by
  decide +kernel

theorem record_block_1695 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 8 1423029 461689330549653504 1384997622904773007=true := by
  decide +kernel

theorem record_block_1696 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 9 474343 1385067991648960512 4155133606202674348=true := by
  decide +kernel

theorem record_block_1697 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 10 158114 4155203974946881536 12465541556096378371=true := by
  decide +kernel

theorem record_block_1698 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 11 52704 12465611924840644608 37396765405777490440=true := by
  decide +kernel

theorem record_block_1699 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 12 17568 37396835774521933824 112190436954820826647=true := by
  decide +kernel
#check record_block_1699

theorem record_block_1700 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 13 5856 112190507323565801472 336571451601950835268=true := by
  decide +kernel

theorem record_block_1701 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 14 1952 336571521970697404416 1009714495543340861131=true := by
  decide +kernel

theorem record_block_1702 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 15 650 1009714565912092213248 3029143627367510938720=true := by
  decide +kernel

theorem record_block_1703 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 16 216 3029143697736276639744 9087431022840021171487=true := by
  decide +kernel

theorem record_block_1704 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 17 72 9087431093208829919232 27262293209257551869788=true := by
  decide +kernel

theorem record_block_1705 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 18 24 27262293279626489757696 81786879768510143964691=true := by
  decide +kernel

theorem record_block_1706 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 19 8 81786879838879469273088 245360639446267920249400=true := by
  decide +kernel

theorem record_block_1707 : checkCanonical recordPredicate [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 20 2 245360639516638407819264 736081918479541249103527=true := by
  decide +kernel

theorem record_block_1708 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 46 9336495095 70368744177664 140737488355327=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_1688
  · exact record_block_1689
  · exact record_block_1690
  · exact record_block_1691
  · exact record_block_1692
  · exact record_block_1693
  · exact record_block_1694
  · exact record_block_1695
  · exact record_block_1696
  · exact record_block_1697
  · exact record_block_1698
  · exact record_block_1699
  · exact record_block_1700
  · exact record_block_1701
  · exact record_block_1702
  · exact record_block_1703
  · exact record_block_1704
  · exact record_block_1705
  · exact record_block_1706
  · exact record_block_1707
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem record_block_1709 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 47 4668247547 140737488355328 281474976710655=true := by
  decide +kernel

theorem record_block_1710 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 48 2334123773 281474976710656 562949953421311=true := by
  decide +kernel

theorem record_block_1711 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 49 1167061886 562949953421312 1125899906842623=true := by
  decide +kernel

theorem record_block_1712 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 50 583530943 1125899906842624 2251799813685247=true := by
  decide +kernel

theorem record_block_1713 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 51 291765471 2251799813685248 4503599627370495=true := by
  decide +kernel

theorem record_block_1714 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 52 145882735 4503599627370496 9007199254740991=true := by
  decide +kernel

theorem record_block_1715 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 53 72941367 9007199254740992 18014398509481983=true := by
  decide +kernel

theorem record_block_1716 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 54 36470683 18014398509481984 36028797018963967=true := by
  decide +kernel

theorem record_block_1717 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 55 18235341 36028797018963968 72057594037927935=true := by
  decide +kernel

theorem record_block_1718 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 56 9117670 72057594037927936 144115188075855871=true := by
  decide +kernel

theorem record_block_1719 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 57 4558835 144115188075855872 288230376151711743=true := by
  decide +kernel

theorem record_block_1720 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 58 2279417 288230376151711744 576460752303423487=true := by
  decide +kernel

theorem record_block_1721 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 59 1139708 576460752303423488 1152921504606846975=true := by
  decide +kernel

theorem record_block_1722 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 60 569854 1152921504606846976 2305843009213693951=true := by
  decide +kernel

theorem record_block_1723 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 61 284927 2305843009213693952 4611686018427387903=true := by
  decide +kernel

theorem record_block_1724 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 62 142463 4611686018427387904 9223372036854775807=true := by
  decide +kernel

theorem record_block_1725 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 63 71231 9223372036854775808 18446744073709551615=true := by
  decide +kernel

theorem record_block_1726 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 64 35615 18446744073709551616 36893488147419103231=true := by
  decide +kernel

theorem record_block_1727 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 65 17807 36893488147419103232 73786976294838206463=true := by
  decide +kernel

theorem record_block_1728 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 66 8903 73786976294838206464 147573952589676412927=true := by
  decide +kernel

theorem record_block_1729 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 67 4451 147573952589676412928 295147905179352825855=true := by
  decide +kernel

theorem record_block_1730 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 68 2225 295147905179352825856 590295810358705651711=true := by
  decide +kernel

theorem record_block_1731 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 69 1112 590295810358705651712 1180591620717411303423=true := by
  decide +kernel

theorem record_block_1732 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 70 556 1180591620717411303424 2361183241434822606847=true := by
  decide +kernel

theorem record_block_1733 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 71 278 2361183241434822606848 4722366482869645213695=true := by
  decide +kernel

theorem record_block_1734 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 72 139 4722366482869645213696 9444732965739290427391=true := by
  decide +kernel

theorem record_block_1735 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 73 69 9444732965739290427392 18889465931478580854783=true := by
  decide +kernel

theorem record_block_1736 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 74 34 18889465931478580854784 37778931862957161709567=true := by
  decide +kernel

theorem record_block_1737 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 75 17 37778931862957161709568 75557863725914323419135=true := by
  decide +kernel

theorem record_block_1738 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 76 8 75557863725914323419136 151115727451828646838271=true := by
  decide +kernel

theorem record_block_1739 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 77 4 151115727451828646838272 302231454903657293676543=true := by
  decide +kernel

theorem record_block_1740 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 78 2 302231454903657293676544 604462909807314587353087=true := by
  decide +kernel

theorem record_block_1741 : checkCanonical recordPredicate [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 79 1 604462909807314587353088 1208925819614629174706175=true := by
  decide +kernel

theorem record_block_1742 : checkCanonical recordPredicate [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 79 656997434900151301756800 1 1=true := by
  rw [checkCanonical, Bool.and_eq_true]
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro i hi
  have hilimit := List.mem_range.mp hi
  interval_cases i
  · exact record_block_0
  · exact record_block_1
  · exact record_block_2
  · exact record_block_11
  · exact record_block_26
  · exact record_block_48
  · exact record_block_74
  · exact record_block_109
  · exact record_block_154
  · exact record_block_210
  · exact record_block_278
  · exact record_block_359
  · exact record_block_454
  · exact record_block_564
  · exact record_block_661
  · exact record_block_754
  · exact record_block_835
  · exact record_block_905
  · exact record_block_965
  · exact record_block_1010
  · exact record_block_1047
  · exact record_block_1070
  · exact record_block_1094
  · exact record_block_1119
  · exact record_block_1145
  · exact record_block_1172
  · exact record_block_1200
  · exact record_block_1229
  · exact record_block_1259
  · exact record_block_1290
  · exact record_block_1321
  · exact record_block_1351
  · exact record_block_1381
  · exact record_block_1410
  · exact record_block_1438
  · exact record_block_1466
  · exact record_block_1493
  · exact record_block_1519
  · exact record_block_1545
  · exact record_block_1570
  · exact record_block_1595
  · exact record_block_1619
  · exact record_block_1642
  · exact record_block_1665
  · exact record_block_1687
  · exact record_block_1708
  · exact record_block_1709
  · exact record_block_1710
  · exact record_block_1711
  · exact record_block_1712
  · exact record_block_1713
  · exact record_block_1714
  · exact record_block_1715
  · exact record_block_1716
  · exact record_block_1717
  · exact record_block_1718
  · exact record_block_1719
  · exact record_block_1720
  · exact record_block_1721
  · exact record_block_1722
  · exact record_block_1723
  · exact record_block_1724
  · exact record_block_1725
  · exact record_block_1726
  · exact record_block_1727
  · exact record_block_1728
  · exact record_block_1729
  · exact record_block_1730
  · exact record_block_1731
  · exact record_block_1732
  · exact record_block_1733
  · exact record_block_1734
  · exact record_block_1735
  · exact record_block_1736
  · exact record_block_1737
  · exact record_block_1738
  · exact record_block_1739
  · exact record_block_1740
  · exact record_block_1741

theorem records_canonical_checked : checkCanonical recordPredicate [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] 79 656997434900151301756800 1 1=true := record_block_1742
end SuperabundantBounds
